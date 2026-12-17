import Statements.DetectingWord
import Proofs.Upper.DetectingStep.Theorem

/-! A single step is polynomial in the previous test count,
with a degree depending only on the alphabet. Iterating the
degree d times still gives an elementary bound. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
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

noncomputable def degree (d P : ℕ) := 4 * (Fintype.card (Letter d P) + 1)

noncomputable def seed (d P g : ℕ) :=
  elementary g (d+P) + roundSize d P d + 2*d+4

theorem polynomial (hd : 2*d+4 ≤ X) (hn : n ≤ X) (hk : k ≤ X) :
    testBase d (n*(k+1)) ≤ X^4 := by
  have h₁ : n*(k+1) ≤ X*(X+1) := Nat.mul_le_mul hn (Nat.succ_le_succ hk)
  have h₂ : d + n*(k+1) + 4 ≤ X^3 := by
    calc
      _ ≤ X + X*(X+1) := by omega
      _ = X*(X+2) := by ring
      _ ≤ X*X^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X^3 := by ring
  exact (Nat.mul_le_mul (show 2*d+2 ≤ X by omega) h₂).trans_eq (pow_succ' X 3).symm

theorem expanded (d P g n : ℕ) :
    testsAt d P g n ≤ seed d P g ^ (degree d P ^ n) := by
  induction n with
  | zero =>
    rw [testsAt,pow_zero,pow_one]
    unfold seed
    omega
  | succ n ih =>
    have ht : seed d P g ≤ seed d P g ^ (degree d P ^ n) :=
      Nat.le_self_pow (pow_ne_zero _ (by unfold degree;positivity)) _
    have hd : 2*d+4 ≤ seed d P g := by unfold seed;omega
    have hn : roundSize d P d ≤ seed d P g := by unfold seed;omega
    rw [testsAt,tests,testCost]
    refine (Nat.pow_le_pow_left (polynomial (hd.trans ht) (hn.trans ht) ih) _).trans_eq ?_
    rw [← pow_mul,← pow_mul,pow_succ (degree d P) n]
    rfl

theorem detecting_prices : DetectingPrices := by
  constructor
  · intro g
    let X := fun p : ℕ × ℕ => p.1+p.2
    have hx := elementary_start X
    have hd : Within (elementaryFamily X) Prod.fst := hx.lower fun _ => Nat.le_add_right ..
    have hp : Within (elementaryFamily X) Prod.snd := hx.lower fun _ => Nat.le_add_left ..
    have hs : Within (elementaryFamily X) (fun p => seed p.1 p.2 g) :=
      (((hx.elementary g).add (RR.round hd hp hd)).add ((Within.const 2).mul hd)).add (.const 4)
    have hL : Within (elementaryFamily X) (fun p => Fintype.card (Letter p.1 p.2)) :=
      (Letter.bound hd hp).lower (fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
    have hdeg : Within (elementaryFamily X) (fun p => degree p.1 p.2) :=
      (Within.const 4).mul (hL.add (.const 1))
    obtain ⟨z,hz⟩ := hs.pow (hdeg.pow hd)
    exact ⟨z,fun d P => (expanded d P g d).trans (hz (d,P))⟩
  intro f
  let I := {p : ℕ × ℕ × ℕ × ℕ // p.1 ≤ p.2.2.1 ∧ p.2.1 ≤ p.2.2.1}
  let X := fun p : I => p.val.2.2.1+p.val.2.2.2
  have hx := RR.start X
  have hl : Within (RR.family X) (fun p => p.val.2.2.1) := hx.lower fun _ => Nat.le_add_right ..
  have hd : Within (RR.family X) (fun p => p.val.1) := hl.lower fun p => p.property.1
  have hp : Within (RR.family X) (fun p => p.val.2.1) := hl.lower fun p => p.property.2
  have h₁ := hl.add (.const 1)
  have h₂ := (((Within.const 2).mul hd).add (.const 4)).mul (h₁.add (.const 1))
  have h₃ := h₁.mul ((RR.round hd hp hd).mul (h₂.add (.const 2)))
  obtain ⟨z,hz⟩ := (h₃.pow hd).mul (RR.nested hx f)
  exact ⟨z,fun d P L t hd hp => hz ⟨(d,P,L,t),hd,hp⟩⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
