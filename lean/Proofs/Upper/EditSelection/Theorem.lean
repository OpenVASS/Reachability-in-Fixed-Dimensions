import Proofs.Upper.EditSelection.Flow
import Proofs.Upper.EditSelection.Subsets

/-! The short integral request in WA Lemma E. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}
    {B D : ℕ} {s : Finset ℕ} {P : Rates I J} {F : Flow I}

theorem threshold_le {S B : ℝ} (hs : 0 ≤ S) (hc : 0 ≤ c)
    (he : B ≤ 2*(4*(coeff n C:ℝ)*(S+n*c))) :
    B ≤ threshold n C * (S+c) := by
  simp only [threshold,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  linarith only [he,show 0 ≤ (coeff n C:ℝ)*n*S by positivity,
    show 0 ≤ (coeff n C:ℝ)*c by positivity]

theorem edit_selection : EditSelection := by
  intro d I J U _ _ _ h k L M C D T G F x c hh hd hplan hg hv hx hf hl
  by_contra hn
  obtain ⟨P,hp,he⟩ := rounded hh hd hplan hg hv hx hn
  have hs : 0 ≤ F.charge h + ∑ j, |Edit.net (items G) x j| :=
    add_nonneg (sum_nonneg fun i _ => sum_nonneg fun t _ => abs_nonneg _)
      (sum_nonneg fun j _ => abs_nonneg _)
  exact hl.not_ge (threshold_le hs hf.cap
    (he.trans (mul_le_mul_of_nonneg_left (value_bound hg hf hp) (by norm_num))))

end Edits

end VASS.Ordinary.Travel.Pricing
