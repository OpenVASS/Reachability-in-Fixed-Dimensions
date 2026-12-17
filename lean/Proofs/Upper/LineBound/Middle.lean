import Proofs.Upper.LineBound.Support
import Proofs.Upper.SplitVisit.Support

namespace VASS.Ordinary.Raw.Line

open Rounding Journey Linear Linear.Ordered Linear.Grouping
variable {d p q r s b t L T B Q : ℕ} {G H W R w u v a c f g : List (Arc d)}
    {x y z : Config d} {i : Fin d} {e : Arc d}

theorem inside_mono (hs : H ⊆ G) (hx : Inside G B x) : Inside H B x := by
  intro i hi
  apply hx
  intro h
  apply hi
  intro c hc
  obtain ⟨⟨p,hp⟩,hn,ht⟩ := hc
  exact h c ⟨⟨p,hp.mono hs⟩,hn,ht⟩

theorem middle_any (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : cycleRank G ≤ 1) (hw : Run G x w y)
    (hx : Inside G (L*fixed L) x) (hy : Inside G (L*fixed L) y) :
    ∃ u c v n, shape G x.pc y.pc (fixed L) u c v ∧ Run G x (u ++ copies c n ++ v) y := by
  let H := G.filter (fun a => decide (a ∈ w))
  have hs : H ⊆ G := fun _ he => (List.mem_filter.mp he).1
  have hr : H ⊆ w := fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
  have h : Run H x w y :=
    hw.restrict fun _ he => List.mem_filter.mpr ⟨hw.walk.subset he,decide_eq_true he⟩
  have hv' : BoundUpdates H L := fun _ he => hv _ (hs he)
  obtain ⟨u,c,v,n,ha,he⟩ := supported_shape ((List.length_filter_le ..).trans hl)
    hv' ((cycleRank_mono hs).trans hg) h.walk hr
  have ht := inside_run (n := n) ha hv' (fun i => by rw [he];exact h.effect_eq i)
    (inside_mono hs hx) (inside_mono hs hy) (fun _ => supported_floor h hr)
  obtain ⟨hb,r,hu,hc,hv⟩ := ha
  exact ⟨u,c,v,n,⟨hb,r,hu.mono hs,hc.mono hs,hv.mono hs⟩,ht.mono hs⟩

end VASS.Ordinary.Raw.Line
