import Proofs.Upper.LineBound.Edges
import Proofs.Upper.LineBound.Middle

namespace VASS.Ordinary.Raw.Line

open Rounding Journey Linear Linear.Ordered Linear.Grouping
variable {d p q r s b t L T B Q : ℕ} {G H W R w u v a c f g : List (Arc d)}
    {x y z : Config d} {i : Fin d} {e : Arc d}

theorem polynomial_line : PolynomialLine := by
  intro d G w x y L hd hl hv hk hw
  let D := L*fixed L
  have hg := thin hk
  have he : G.length*(d*D) ≤ strip L := Nat.mul_le_mul hl (Nat.mul_le_mul_right _ hd)
  obtain ⟨a,r,z,ha,h₁,hr,hz⟩ := approach_any hg hw D
  have hm : a.length ≤ strip L := h₁.trans he
  change ∃ u c v n, shape G x.pc y.pc (strip L + fixed L + strip L) u c v ∧
    Run G x (u ++ copies c n ++ v) y
  rcases hz with hz | rfl
  · obtain ⟨b,s,t,hb,h₂,hs,ht⟩ := approach_any hg.reverse hr.reverse D
    have hp := hb.reverse
    have ht' := hs.reverse
    rw [back_back] at hp ht'
    have hn : (back b).length ≤ strip L := by
      rw [back_length];rw [back_length] at h₂;exact h₂.trans he
    have hdeep : Inside G D t := by
      rcases ht with h|rfl
      · have := h.reverse
        rwa [back_back] at this
      · exact hz
    obtain ⟨u,c,v,n,⟨h₃,p,hu,hc,hv⟩,hw'⟩ := middle_any hl hv hk ht' hz hdeep
    refine ⟨a ++ u,c,v ++ back b,n,⟨?_,p,ha.walk.append hu,hc,hv.append hp.walk⟩,?_⟩
    · rw [List.length_append,List.length_append];omega
    · simpa only [List.append_assoc] using (ha.append hw').append hp
  · exact ⟨a,[],[],0,⟨by simp;omega,_,ha.walk,.nil _,.nil _⟩,by simpa using ha⟩

end VASS.Ordinary.Raw.Line
