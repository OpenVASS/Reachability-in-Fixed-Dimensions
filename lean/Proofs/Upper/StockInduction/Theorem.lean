import Proofs.Upper.StockInduction.Quiet

/-! Every recursive call is on a proper subset of the stock
tests. The original graph and alphabet bounds are invariant.
All scene enlargements fit in one common Y. -/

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
variable {e₀ f₀ f₁ j₁ b₁ : ℕ}

theorem low_choice (h : StockRules r c e w₀ t₀ m₀ B₀ f)
    (sc : Scene G A H L) (hD : Entry G A H Z P D L a b)
    (hr : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hq : rankOn (silentSpace H A.waiting) T ≤ 1) (hab : a ≤ b)
    (hv : Visits G A a (b+1) cs) (hpool : PoolsAt G A cs)
    (hn : cs.length ≤ L+1) (hp : Ledger.Paid T x (moves cs))
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b (moves cs) L)
    (hY : room N L o ≤ Y₀) (hR : Monotone R₀) :
    Z.Choice G A (silentSpace H A.waiting) T x a b (moves cs) c (r-1) (capacity f Y₀ o) R₀
      (testCount d P N (price B₀ D) o) 1 := by
  obtain ⟨b₁,f₁,hb,hf,hbase,_⟩ := h.bases
  have h₁ := (room_lower ..).trans hY
  have h₂ (i) := capacity_lower (o := o) (by omega : 1 ≤ Y₀) (by omega : L ≤ Y₀) hf i
  have h₃ := hbase G A H Z T x cs R₀ sc hD hr hq hab hv hpool hn hp hz hR
  exact h₃.relax ((price.mono hb le_rfl).trans ((Nat.le_add_left ..).trans (tests_lower ..)))
    h₂ fun _ => Nat.mul_le_mul_left _ (h₂ _)

theorem stock_induction : StockInduction := by
  intro d P D L r c e w t m B f o Y G A H R h N hY hR
  induction o generalizing L R with
  | zero =>
    intro a b Z T x cs sc hD V ho hr hab hv hpool _ hn hp hz
    exact low_choice h sc hD hr (by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ho),rank_empty]
      omega)
      hab hv hpool hn hp hz hY hR
  | succ o ih =>
    intro a b Z T x cs sc hD V ho hr hab hv hpool hc hn hp hz
    by_cases hq : rankOn V T ≤ 1
    · exact low_choice h sc hD hr hq hab hv hpool hn hp hz hY hR
    let X := nextSize N L
    let k := testCount d P N (price B D) o
    let μ (i) := Y * capacity f Y o i
    have hX : room N X o ≤ Y := (room_next ..).trans hY
    have h₀ := (room_lower ..).trans hX
    have h₁ : expanded (expanded L) + 1 ≤ X := next_lower ..
    have h₂ := le_expanded L
    have h₃ := le_expanded (expanded L)
    have h₄ : 1 ≤ Y := by omega
    have h₅ : price B D ≤ k := (Nat.le_add_left ..).trans (tests_lower ..)
    have h₆ : N+1+(expanded L+1) ≤ Y := by omega
    have h₇ : Monotone μ := fun _ _ he => Nat.mul_le_mul_left _ (capacity_mono f Y o he)
    have h₈ := h.test (o := o) sc.dim (hD.visits.trans hD.size) (by omega : L ≤ Y) h₄ h₇
      (fun _ => Nat.le_mul_of_pos_left _ h₄)
    have hquiet : QuietOn G A H T P D (expanded L) r c w
        (Fintype.card (Letter d P)+(N+1)*k) μ R :=
      quiet_step h (scene_mono sc h₂) hr (Nat.lt_of_not_ge hq) ho (X := X) le_rfl
        (by omega) h₆ h₅ (fun R hR => ih R hX hR) hR
    have hword := h.guard G A H Z T x cs μ R sc hD h.index hr h.inherited hab hv hpool hc hn hp hz
      h₇ hR h₈.positive h₈.cap h₈.failed hquiet
    have hμ (i) : μ i ≤ capacity f Y (o+1) i := by
      rw [capacity_succ]
      exact Nat.le_mul_of_pos_left _ h₄
    apply hword.relax (tests_next ..) hμ
    intro i
    rw [one_mul,capacity_succ]
    exact Nat.mul_le_mul_right _ (by omega)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
