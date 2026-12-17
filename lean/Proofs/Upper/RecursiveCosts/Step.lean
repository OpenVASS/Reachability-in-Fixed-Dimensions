import Statements.RecursiveCosts
import Proofs.Upper.GapLetters.Theorem

/-! Keep a single size parameter large enough for every
descendant. There are two squarings per level. The reservation
and the count of pieces add only polynomial factors. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}
variable {w₀ : ℕ} {Γ' : Finset (Letter d P)}
variable {B₀ Y₀ : ℕ}

theorem expanded_mono (h : L ≤ M) : expanded L ≤ expanded M :=
  Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h)

theorem le_expanded (L : ℕ) : L ≤ expanded L := Reservation.square_le _

theorem expand_bound (h : L+N+10 ≤ X) : expanded L + N + 10 ≤ X^2 := by
  unfold expanded
  nlinarith

theorem next_bound (N L : ℕ) : nextSize N L + N + 10 ≤ (L+N+10)^16 := by
  let X := L+N+10
  let M := expanded (expanded L)
  have h : M+N+10 ≤ X^4 := by
    rw [show 4 = 2*2 from rfl,pow_mul]
    exact expand_bound (expand_bound le_rfl)
  have h₀ : (M+1)*2+1 ≤ (X^4)^2 := by nlinarith
  have h₁ : N+1 ≤ X^4 := by omega
  have h₂ : nextSize N L ≤ (X^4)^2 * X^4 := Nat.mul_le_mul h₀ h₁
  change nextSize N L + N + 10 ≤ X^16
  have h₃ : X^4 * (X^4)^2 + X^4 ≤ (X^4)^4 := by
    have hh : 2 ≤ X^4 := by omega
    have h₄ : X^4 ≤ (X^4)^2 := by nlinarith
    have h₅ : X^4 + 1 ≤ (X^4)^2 := by nlinarith
    have h₆ := Nat.mul_le_mul_right ((X^4)^2) h₅
    nlinarith only [h₄,h₆]
  rw [show 16 = 4*4 from rfl,pow_mul]
  rw [mul_comm] at h₂
  exact le_trans (by omega) h₃

theorem room_next (N L o : ℕ) : room N (nextSize N L) o ≤ room N L (o+1) := by
  unfold room
  rw [pow_succ' 16 o,pow_mul]
  exact Nat.pow_le_pow_left (next_bound ..) _

theorem room_lower (N L o : ℕ) : L+N+10 ≤ room N L o :=
  Nat.le_self_pow (by positivity : (16:ℕ)^o ≠ 0) _

theorem next_lower (N L : ℕ) : expanded (expanded L) + 1 ≤ nextSize N L := by
  have h := Nat.le_mul_of_pos_right ((expanded (expanded L)+1)*2+1) (Nat.succ_pos N)
  exact le_trans (by omega) h

theorem capacity_succ (f Y o h : ℕ) : capacity f Y (o+1) h = Y*(Y*capacity f Y o h) := by
  rw [capacity,capacity,Nat.mul_add,pow_add]
  ring

theorem capacity_lower (h₀ : 1 ≤ Y₀) (hl : L ≤ Y₀) (he : e ≤ f) (h : ℕ) :
    price e (L+h) ≤ capacity f Y₀ o h :=
  (price.mono he (Nat.add_le_add_right hl h)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos h₀))

theorem capacity_mono (f Y o : ℕ) : Monotone (capacity f Y o) :=
  fun _ _ h => Nat.mul_le_mul_left _ (price.mono le_rfl (Nat.add_le_add_left h _))

theorem tests_lower (d P N B o : ℕ) :
    2*d+4+(Fintype.card (Letter d P)+N+1)+B ≤ testCount d P N B o :=
  Nat.le_self_pow (pow_ne_zero _ (by positivity)) _

theorem tests_next (d P N B o : ℕ) :
    let A := Fintype.card (Letter d P)
    testCost d (A+(N+1)*testCount d P N B o) A ≤ testCount d P N B (o+1) := by
  intro A
  let X := testCount d P N B o
  have h : 2*d+4+(A+N+1)+B ≤ X := tests_lower ..
  have hm : testBase d (A+(N+1)*X) ≤ X^4 := by
    apply le_trans _ (RD.polynomial (d := d) (n := A+N+1) (k := X) (by omega) (by omega) le_rfl)
    unfold testBase
    exact Nat.mul_le_mul_left _ (by nlinarith)
  exact (Nat.pow_le_pow_left hm (A+1)).trans_eq (by
    dsimp [X,testCount,A]
    rw [←pow_mul,←pow_mul,pow_succ _ o])

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
