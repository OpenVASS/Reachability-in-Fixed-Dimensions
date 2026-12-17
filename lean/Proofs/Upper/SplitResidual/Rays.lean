import Statements.SplitResidual
import Proofs.Upper.AdvanceStock.Combine
import Proofs.Upper.AdvanceRays.Theorem

/-! Add the total form to the list of signed rows. Its variation is then
additive along with the expense at the individual positions. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Residual

open Ray

variable {J : Type} [Fintype J] {L : List (Form d J)} {z₀ a₀ b₀ c₀ : J → ℝ}


noncomputable abbrev tests (L : List (Form d J)) (z₀ : J → ℝ) :=
  matrix ∅ 0 (L.sum :: L) z₀

theorem total_add (ha : Weak (tests L z₀) a₀) (hb : Weak (tests L z₀) b₀) :
    variation (value L.sum (a₀+b₀)) =
      variation (value L.sum a₀) + variation (value L.sum b₀) :=
  variation_add ha hb List.mem_cons_self

theorem cost_add (ha : Weak (tests L z₀) a₀) (hb : Weak (tests L z₀) b₀) :
    expense (word L (a₀+b₀)) = expense (word L a₀) + expense (word L b₀) := by
  have ht := Ray.expense_add ha hb
  simp only [word,List.map_cons,expense_cons,total_add ha hb] at ht
  rw [add_add_add_comm (variation (value L.sum a₀))
    _ (variation (value L.sum b₀))] at ht
  exact add_left_cancel ht

theorem gap (h : Small (tests L z₀) B a₀) (hi : i ∈ R)
    (hn : value L.sum a₀ i ≠ 0) :
    1 ≤ mass R (variation (value L.sum a₀)) := by
  have hp := weak_sign h.weak (A' := L.sum) List.mem_cons_self i
  obtain ⟨k,_,hk⟩ := h.2 (.inr (⟨0,by simp⟩,i))
  change evaluate (signed (L.sum i) z₀) a₀ = k at hk
  have he : variation (value L.sum a₀) i = k := (abs_signed hp).trans hk
  have hk' : 0 < k := by
    have : (0:ℝ) < k := he ▸ (show 0 < variation (value L.sum a₀) i from abs_pos.mpr hn)
    exact_mod_cast this
  apply le_trans _ (le_mass hi (x := variation (value L.sum a₀)) (fun _ _ => abs_nonneg _))
  rw [he]
  exact_mod_cast (show 1 ≤ k from hk')

theorem cost (h : Small (tests L z₀) B a₀) :
    travel Finset.univ (word L a₀) ≤ (d * ((L.length+1+1)*B) : ℕ) := by
  have hb (i) : expense (word L a₀) i ≤ ((L.length+1+1)*B:ℕ) := by
    have hs := (small_plan h).cost i
    simp only [List.length_cons,word,List.map_cons,expense_cons,Pi.add_apply] at hs
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hs
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => hb i)
  simpa [travel,mass] using ht

end Residual
end VASS.Linear.Ledger
