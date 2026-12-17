import Proofs.Upper.Rounding.Batch
import Proofs.Upper.Axes.Insert

/-! Each tour visits a root of every simple cycle in the graph. Counts
with different indices can refer to the same closed word. -/

namespace VASS.Ordinary.Rounding

variable {d s : ℕ} {G T : List (Arc d)} {I : Type}

theorem insert (ht : Tour G s T) (C : I → List (Arc d))
    (hc : ∀ i, SimpleCycle G (C i)) (m : I → ℕ) (S : Finset I) :
    ∃ u, Tour G s u ∧ u.length = T.length + ∑ i ∈ S, m i * (C i).length ∧
      ∀ j, effect u j = effect T j + ∑ i ∈ S, (m i : ℤ) * effect (C i) j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨T,ht,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u,hu,hl,he⟩ := ih
    obtain ⟨v,hv,hv',hg⟩ := hu.amplify [C i]
      (fun c h => by rw [List.mem_singleton.mp h];exact hc i) (m i)
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hv' hg
    refine ⟨v,hv,?_,fun j => ?_⟩
    · rw [hv',hl,Finset.sum_insert hi];omega
    · rw [hg,he,Finset.sum_insert hi];omega

variable [Fintype I]

theorem one_tour (ht : Tour G s T) (C : I → List (Arc d))
    (hc : ∀ i, SimpleCycle G (C i)) (n : I → ℕ) (p k : ℕ) :
    ∃ u, Walk G s u s ∧
      u.length = T.length + total C (fun i => batch p (n i) k) ∧
      ∀ j, effect u j = effect T j + volume C (fun i => batch p (n i) k) j := by
  obtain ⟨u,hu,hl,he⟩ := insert ht C hc (fun i => batch p (n i) k) Finset.univ
  exact ⟨u,hu.1,hl,he⟩

end VASS.Ordinary.Rounding
