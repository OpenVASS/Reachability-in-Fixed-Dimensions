import Statements.ReleaseCuts
import Proofs.Upper.RankTwoHeight.Theorem
import Proofs.Upper.Entrance.Cut

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}

theorem rankOn_mono (H : Space d) (h : U ⊆ W) : rankOn H U ≤ rankOn H W := by
  have hle : silentSpace H W ≤ silentSpace H U :=
    fun _ hm => ⟨hm.1,fun i hi => hm.2 i (h hi)⟩
  have := dim_le hle
  have := rank_sum H U
  have := rank_sum H W
  omega

namespace Portion

theorem first_cover (hw : Walk G p w q) (hc : StrictCover G W p w) :
    ∃ u e t r v, w = (u ++ [e]) ++ t ∧ Walk G p (u ++ [e]) r ∧ Walk G r t q ∧
      ¬StrictCover G W p u ∧ (∃ z, u ++ [e] = z ++ v) ∧
      Walk G r v r ∧ StrictGain W v := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    obtain ⟨u,v,t,r,h,_,_,_,j,_,hj⟩ := hc
    obtain ⟨h',_⟩ := List.append_eq_nil_iff.mp h.symm
    obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp h'
    simp at hj
  | append_singleton w e ih =>
    obtain ⟨k,hw',he⟩ := hw.cut
    by_cases h : StrictCover G W p w
    · obtain ⟨u,a,t,r,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ih hw' h
      exact ⟨u,a,t++[e],r,v,by rw [h₁,List.append_assoc],h₂,h₃.append he,h₄,h₅,h₆,h₇⟩
    obtain ⟨u,v,t,r,h₁,h₂,h₃,h₄⟩ := hc
    cases t using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at h₁
      have h' := h₂.append h₃
      rw [← h₁] at h'
      have eq := Heights.unique h' hw
      subst r
      exact ⟨w,e,[],q,v,(List.append_nil _).symm,hw,.nil _,h,⟨u,h₁⟩,h₃,h₄⟩
    | append_singleton t a =>
      rw [← List.append_assoc,List.append_singleton_inj] at h₁
      exact (h ⟨u,v,t,r,h₁.1,h₂,h₃,h₄⟩).elim

theorem safe_suffix (hv : Legal W x (u ++ v)) (hg : ∀ i ∈ W, 0 ≤ effect v i) :
    Legal W (x + effect (u++v)) v := by
  apply (legal_cut hv).2.increase
  intro i hi
  rw [Pi.add_apply,Pi.add_apply,effect_append,← add_assoc]
  exact le_add_of_nonneg_right (hg _ hi)

end Portion
end VASS.Ordinary.Raw.Terminal
