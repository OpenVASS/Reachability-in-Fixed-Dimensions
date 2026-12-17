import Proofs.Upper.LogTraversal.Sequence
import Proofs.Upper.LogTraversal.OneSign

/-! Take out the guards paid by a potential or by one weak sign.
Only the distinguished mixed coordinate needs the protected-tour
estimate. All the others can pay the length of a whole batch. -/

namespace VASS.Ordinary.Raw.Dyadic

open Rounding
variable {d k F m D N r s a b j M U E : ℕ} {G T W w u v : List (Arc d)}
    {x y : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {t : ℕ → ℕ}

theorem log_traversal : LogTraversal := by
  classical
  intro d I _ G x y S i T W C n k F m hk hg hv ht hw hb ha hs hm hf N he
  let D := period (grain k F) m
  let U := S.filter fun l => BothSigns G l ∧ ¬Floor G x l
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := credit k F m
  have h : Setup G x y U i T W C n k F m D N t := by
    refine ⟨hk,hv,ht,hw,hb,ha,hs,hm,he,h₁,h₂,period_pos (grain_pos ..),h₃,h₄,?_⟩
    intro l hl
    obtain ⟨hl,hg',hn⟩ := Finset.mem_filter.mp hl
    obtain ⟨hd,hh⟩ := (hf l hl).resolve_left hn
    refine ⟨hd,?_⟩
    by_cases e : l = i
    · subst l
      exact .inl ⟨rfl,ht.drift hg'⟩
    exact .inr (hh hg' e)
  obtain ⟨w,hw,hl,he',hl'⟩ := h.complete
  refine ⟨w,hw,?_,he',hl'⟩
  intro u v e l hu
  by_cases h₀ : Floor G x l
  · rw [e] at hw
    obtain ⟨_,hp,_⟩ := hw.cut
    exact h₀ _ _ hp
  by_cases hi : BothSigns G l
  · exact hl _ _ e l (Finset.mem_filter.mpr ⟨hu,hi,h₀⟩)
  exact restore_guard hg hv hi hw (he' l) ((hf _ hu).resolve_left h₀).1 e

end VASS.Ordinary.Raw.Dyadic
