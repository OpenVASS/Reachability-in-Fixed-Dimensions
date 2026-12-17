import Proofs.Upper.Minima.Partition
import Proofs.Upper.Components.Project

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}

def project (J : Journey d) (f : GuardMap d) (X Y : Config d) : Journey d :=
  ⟨J.graph.map f.edge,J.word.map f.edge,X,Y⟩

theorem control (hx : f.Ties s J.start X) (hy : f.Ties s J.finish Y)
    (h : (project J f X Y).instanceOf.control p) : J.instanceOf.control p := by
  rcases h with h|h|⟨a,ha,h⟩
  · exact .inl (h.trans hx.1.symm)
  · exact .inr (.inl (h.trans hy.1.symm))
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact .inr (.inr ⟨_,he,h⟩)

theorem strong (hx : f.Ties s J.start X) (hy : f.Ties s J.finish Y)
    (h : J.instanceOf.stronglyConnected) :
    (project J f X Y).instanceOf.stronglyConnected := by
  intro p q hp hq
  obtain ⟨w,hw⟩ := Instance.traffic h (control hx hy hp) (control hx hy hq)
  exact (push f hw).transitive

theorem ready (hj : Chain.Ready L (.visit J))
    (hx : f.Ties s J.start X) (hy : f.Ties s J.finish Y)
    (h : Run (J.graph.map f.edge) X (J.word.map f.edge) Y)
    (hb : BoundUpdates (J.graph.map f.edge) M) (hm : M ≤ B) (hl : L ≤ B) :
    Chain.Ready B (.visit (project J f X Y)) := by
  obtain ⟨hg,_,hh,_,hs⟩ := hj
  refine ⟨?_,fun _ he i => (hb _ he i).trans hm,strong hx hy hh,h,?_⟩
  · rw [project,List.length_map];exact hg.trans hl
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact List.mem_map_of_mem (hs ha)

end VASS.Ordinary.Raw.Minimum
