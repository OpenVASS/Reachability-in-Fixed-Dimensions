import Proofs.Upper.Reserves.Side
import Proofs.Upper.Family.Simultaneous

namespace VASS.Linear.Ordered.Family
open Schedule

theorem initialize_sides : InitializeSides := by
  intro I X J T U _ d M s c F hv hs i x hx
  obtain ⟨m,n,A,B,a,b,ha,hb,hm,hy⟩ := hs i x hx
  obtain ⟨r,hr,hrm⟩ := initialize_side A _ _ a (hv.parts i).support ha
  obtain ⟨q,hq,hqm⟩ := initialize_side B _ _ b (hv.parts i).support hb
  obtain ⟨y,h,hl,he,ht,hother⟩ := hy r q (fun k => (hr.1 k).le) (fun k => (hq.1 k).le)
  refine ⟨y,h,⟨h.1,?_⟩,?_,?_,?_,hother⟩
  · intro t
    obtain ⟨j,hj,hj'⟩ := ht t
    dsimp only at hj'
    rcases hj' with e | e | e | e
    · rw [e];exact hr.2.1 j hj
    · rw [e];exact hq.2.1 j hj
    · rw [e];exact hr.2.2.2 j hj
    · rw [e];exact hq.2.2.2 j hj
  · rw [hl];exact hr.2.2
  · rw [he];exact hq.2.2
  · rw [hl,he]
    have ht' : A.endpoint a r - B.endpoint b q = (a-b) + (A.movement r - B.movement q) := by
      unfold endpoint;abel
    rw [ht']
    exact (F.part i).space.add_mem hm ((F.part i).space.sub_mem hrm hqm)

end VASS.Linear.Ordered.Family
