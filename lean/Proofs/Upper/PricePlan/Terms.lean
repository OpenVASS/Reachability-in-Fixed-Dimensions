import Statements.PricePlan
import Proofs.Upper.DatedPrices.Theorem
import Proofs.Upper.ReturnPrices.Apply

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b : ℝ} {m B C D H l c : ℕ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}
    {Q : K → Query d J} {Z : K → I → Arc d → ℤ}

theorem pricePower_pos (C E M : ℕ) : 1 ≤ pricePower C E M :=
  Nat.one_le_pow _ _ (by omega)

theorem pricePower_mono (hc : C ≤ D) (he : E ≤ L) (hm : M ≤ H) :
    pricePower C E M ≤ pricePower D L H := by
  unfold pricePower
  gcongr
  omega

namespace Query

variable [Fintype K]

theorem common_size (Q : K → Query d J) : ∃ M, ∀ a, (Q a).Small M := by
  let w (a : K) := (Q a).word.length + ∑ i, (Q a).base.stock i
  refine ⟨∑ a, w a,fun a => ?_⟩
  have ha : w a ≤ ∑ a, w a := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ a)
  refine ⟨(Nat.le_add_right ..).trans ha,fun i _ => ?_⟩
  exact (single_le_sum (f:=(Q a).base.stock) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    ((Nat.le_add_left ..).trans ha)

def priced (Q : K → Query d J) (Z : K → I → Arc d → ℤ) (F : Account I) (date : K → ℕ)
    (a : K) : Term d I J := ⟨Q a,Z a,F.rate (date a),0⟩

variable [Fintype I]

theorem dated (hq : ∀ a, (Q a).Ready L)
    (hs : ∀ a, (Q a).Small M) (hl : ∀ a, Limited (Q a).graph (Z a) L)
    (hh : 0 < h) (hf : F.Pays h date (fun a => readings (Z a) (Q a).word) x)
    (ht : ∀ a, x a ≠ 0 → ∀ r, 1 ≤ r → r ≤ pricePower C E M → ∀ y, (Q a).substitute r y →
      -((L:ℝ) * y.length) ≤ F.rate (date a) ⬝ᵥ readings (Z a) y) :
    Dated F h date (priced Q Z F date) x (Data.initial d (Fintype.card I) L C E M) L := by
  refine ⟨hh,hf.order,Nat.lt_succ_self _,le_rfl,Nat.cast_nonneg _,hf.nonneg,hf.times,
    hq,hl,?_,hs,fun _ _ => rfl,?_⟩
  · intro a
    change (Q a).guard.card ≤ d
    exact (card_le_univ _).trans (Fintype.card_fin _).le
  intro a ha
  refine ⟨hq a,hl a,?_⟩
  intro r hr hr' y hy
  simp only [reserve,priced,value,mul_zero,add_zero]
  exact neg_le_iff_add_nonneg.mp (ht a ha r hr hr' y hy)

theorem priced_cost (Q : K → Query d J) (Z : K → I → Arc d → ℤ) (F : Account I)
    (date : K → ℕ) (x : K → ℝ) :
    x ⬝ᵥ costs (priced Q Z F date) = F.value date (fun a => readings (Z a) (Q a).word) x := by
  simp [costs,priced,Term.gain,value,Account.value,dotProduct]

end Query

end VASS.Ordinary.Travel.Pricing
