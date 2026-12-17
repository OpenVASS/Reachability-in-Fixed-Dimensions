import Proofs.Upper.Mixed.Bridges
import Proofs.Upper.Mixed.Names

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

open Linear.Ordered Linear.Grouping

theorem sub_ker (h : H ⊆ box G i K) : cycleSpace H ≤ Plane.ker G i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,⟨⟨p,hp⟩,_⟩,rfl⟩
  have hm := closed_space (project_walk h hp)
  rw [projection] at hm
  have he : effect w i = 0 := by simpa [cost] using cycle_zero h hp
  exact Plane.mem_ker.mpr ⟨hm,by rw [liftRow,he,Int.cast_zero]⟩

theorem below (h : H ⊆ box G i K) (hi : Live G i) : cycleRank H < cycleRank G :=
  lt_of_le_of_lt (dim_le (sub_ker h)) (dim_lt hi.active.wall_lt)

theorem inactive (h : H ⊆ box G i K) (hi : Live G i)
    (hr : cycleRank G ≤ cycleRank H + 1) (hj : Silent H j) : Plane.Parallel G i j := by
  have ht : cycleSpace H = Plane.ker G i := by
    apply equal_space (sub_ker h)
    have := dim_lt hi.active.wall_lt
    unfold cycleRank at hr
    unfold Plane.ker
    omega
  have hz : cycleSpace H ≤ Plane.ker H j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    exact Plane.mem_ker.mpr ⟨Submodule.subset_span ⟨_,hc,rfl⟩,by rw [liftRow,hj c hc,Int.cast_zero]⟩
  intro a ha he
  have h' := (Plane.mem_ker (i := i)).mpr ⟨ha,he⟩
  rw [← ht] at h'
  exact (Plane.mem_ker.mp (hz h')).2

theorem paid (hi : Live G i) (hw : Run (trim G x i K) (up i K x) w y)
    (hr : ComponentRoute (trim G x i K) (up i K x) w y js bs)
    (hj : J ∈ js) (hm : cycleRank G ≤ cycleRank J.graph+1) : Paid J := by
  obtain ⟨u,hu⟩ := slot_prefix hr.itinerary hj hw (fun _ h => (hr.slots _ h).word)
  have hs := hr.slots J hj
  intro j h
  have hp := inactive (hs.sub.trans trim_sub) hi hm h
  have hf := (floor hp).next hu
  have hf' : Floor J.graph J.start j := fun _ _ g => hf _ _ (g.mono hs.sub)
  have ht := (links (x := J.start) (y := J.finish) (G := J.graph) hs.strong).2.2
  exact ⟨hf',reverse_floor hs.run ht hf' h hs.strong⟩

end VASS.Ordinary.Raw.Exchange
