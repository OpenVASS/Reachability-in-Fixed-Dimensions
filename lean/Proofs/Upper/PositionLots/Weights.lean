import Statements.PositionLots
import Proofs.Upper.ExtraSupply.Theorem

/-! For the left and right requirements use just the negative and
positive parts of a retained change. The per-letter bound for Lemma E
depends only on the two row counts and the original edge bound. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}

variable {Q : Query d Empty} {f : J ⊕ I → Arc d → ℤ} {T : ℕ → Finset J}

theorem lot_valid (ht : t < h) (hq : Q.Ready L) (hm : Q.Small M)
    (hg : Q.guard.card ≤ k) (hf : Limited Q.graph f L)
    (hz : ∀ i, i ∉ T t → f (.inl i) = fun _ => 0) : (makeLot t Q f).Valid h k L M T := by
  refine ⟨ht,hq,hm,hg,hf,fun _ => le_max_left ..,fun _ => le_max_left ..,?_,?_,
    fun _ => rfl,rfl⟩
  · intro i hi
    simp [makeLot,readings,hz i hi]
  intro i
  change max 0 (readings f Q.word (.inl i)) =
    max 0 (-readings f Q.word (.inl i)) + readings f Q.word (.inl i)
  generalize readings f Q.word (.inl i) = x
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx,max_eq_left (neg_nonpos.mpr hx),zero_add]
  rw [max_eq_left hx,max_eq_right (neg_nonneg.mpr hx),neg_add_cancel]

theorem readings_abs {f : J → Arc d → ℤ}
    (hw : w ⊆ G) (hf : Limited G f L) (j : J) : |readings f w j| ≤ (L:ℝ)*w.length := by
  unfold readings
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,mul_comm]
  exact_mod_cast reading_bound hw hf j

theorem parts (x : ℝ) : max 0 (-x) + max 0 x = |x| := by
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx,max_eq_left (neg_nonpos.mpr hx),zero_add,abs_of_nonneg hx]
  rw [max_eq_left hx,max_eq_right (neg_nonneg.mpr hx),add_zero,abs_of_nonpos hx]

theorem lot_limited [Fintype J] [Fintype I] (t : ℕ) (hq : Q.Ready L)
    (hf : Limited Q.graph f L) :
    (makeLot t Q f).item.Limited (weight (Fintype.card J) (Fintype.card I) L) := by
  refine ⟨fun _ => le_max_left ..,fun _ => le_max_left ..,Nat.cast_nonneg _,?_⟩
  simp only [makeLot,parts]
  have hu := hq.allowed.1.trace.subset
  refine (add_le_add
    (sum_le_sum (s := univ) (fun i _ => readings_abs hu hf (.inl i)))
    (sum_le_sum (s := univ) (fun j _ => readings_abs hu hf (.inr j)))).trans ?_
  simp only [weight,sum_const,card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  linarith only [Nat.cast_nonneg (α := ℝ) Q.word.length]

end VASS.Ordinary.Travel.Pricing.Tiles
