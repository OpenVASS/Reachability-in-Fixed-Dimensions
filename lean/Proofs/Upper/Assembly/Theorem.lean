import Statements.AssemblyAnswer
import Proofs.Upper.Assembly.Designation
import Proofs.Upper.TerminalAnswer.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}
variable {K : ℕ} {j' : Fin (h+1)} {n : (i : Fin h) → Fin (A.size i) → Fin (A.width i) → ℝ}
    {z : (i : Fin h) → Fin (A.size i+1) → Stock d} {E : Fin h → ℝ}
variable {u m : A.X → ℕ}

theorem private_injective (A : Assembly d h) (i : Fin h) (b : Bool) :
    Function.Injective (A.privateVar i b) := by
  intro x y e
  simpa [privateVar] using e

theorem extract (ha : Answer A.system A.original u m (envelope K) R S T Q) :
    A.Assignment u m K R S Q T := by
  refine ⟨ha,?_,?_,?_,?_⟩
  · intro j k
    have e := ha.exactRows (.inl ⟨j,k⟩)
    simp only [system] at e
    rw [row,gather_read,gather_read] at e
    exact e
  · intro i k
    have e := ha.exactRows (.inr (i,k))
    simp only [system] at e
    rwa [row,minus_read,minus_read,gather_read,gather_read,gather_read,gather_read] at e
  · intro i b k
    simpa [combine] using ha.base (A.port i b k)
  · intro i
    obtain ⟨n,z,hs⟩ := ha.intervals i
    refine ⟨n,z,hs,fun b => ⟨?_,?_,?_⟩⟩
    · intro k hk
      have hm : 0 < read (unit (A.port i b k)) m := ha.marked.2 ⟨i,b,⟨k,hk⟩⟩
      rw [unit_read] at hm
      exact Int.ofNat_lt.mp hm
    · intro j
      have he : 1 ≤ read (A.check i ⟨b,j⟩) m := hs.positive _
      rw [check,gather_read,var_eq] at he
      exact he
    · intro k
      have he : read (A.endRow i b k) m = z (boundary (A.size i) b) k := by
        cases b
        · exact hs.start _
        · exact hs.finish _
      rw [endRow,plus_read,unit_read,gather_read] at he
      exact he.symm

theorem choice : Choice := by
  intro d h A K R P W S Q T n z E hs hl hd hp sc
  obtain ⟨he,hc,hr,hv,hi,hsep,hdes⟩ := ready_rule A K R n z E hs hl hd
  have hh := cubic hs.pos
  rcases terminal_answer A.system (coeff K) (envelope K) P R W S T Q A.original A.designated
      n z (rhs R K) E (by omega) he hc hp sc hr hv hi hsep hdes with ⟨⟨i,b,k,hk⟩,h⟩|⟨u,m,ha⟩|h
  · left
    refine ⟨i,b,k,hk,?_⟩
    change evaluate (A.mark ⟨i,b,⟨k,hk⟩⟩) A.designated ≤ A.exterior R K at h
    rw [mark_eq] at h
    exact (congrFun (port_old A i b) k) ▸ h
  · exact .inr (.inl ⟨u,m,extract ha⟩)
  · exact .inr (.inr h)


end Assembly
end
end VASS.Ordinary.Raw.Terminal
