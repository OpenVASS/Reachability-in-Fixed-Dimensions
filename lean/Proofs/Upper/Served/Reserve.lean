import Proofs.Upper.Served.Boost
import Proofs.Upper.Served.Cut

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


variable {j : Fin d} {n : ℕ}

theorem Reserved.cut (h : Reserved J L i) (hv : BoundUpdates J.graph L)
    (he : J.word = u ++ v ++ w) (hu : Run J.graph J.start u x)
    (hw : Run J.graph y w J.finish) :
    Reserved ⟨J.graph,v,x,y⟩ L i := by
  unfold Reserved at h
  rw [he,List.length_append,List.length_append,add_mul,add_mul] at h
  have := effect_bound hu.subset i L (fun _ h => hv _ h _)
  have := hu.effect_eq i
  have := hw.stock_le i L (fun _ h => hv _ h _)
  change v.length*L ≤ min (x.stock i) (y.stock i)
  omega

theorem reserve_cut : ReserveCut := by
  intro d J L hv x y u v w he hu hw i hi
  exact hi.cut hv he hu hw

theorem Reserved.inflate (h : Reserved J L i) (j : Fin d) (n : ℕ) :
    Reserved (Raw.inflate J j n) L i :=
  h.trans (min_le_min (boost_ge ..) (boost_ge ..))

theorem reserve_self (J : Journey d) (i : Fin d) (L : ℕ) :
    Reserved (inflate J i (J.word.length*L)) L i := by
  simp [Reserved,inflate]

theorem Served.distance_le (h : Served L J) : distance J ≤ J.word.length*L := by
  apply Finset.sup_le
  intro i _
  rw [h.run.effect_eq,add_comm,add_sub_cancel_right]
  exact effect_bound h.run.subset i L (fun _ he => h.updates _ he _)

theorem Reserved.funded (h : Reserved J L i) (hs : Served L J) (hn : 0 < n) :
    ¬Unfunded J n i := by
  intro hu
  have hm := (hs.distance_le.trans h).trans (min_le_max ..)
  exact hu.2.not_ge (hm.trans (Nat.le_mul_of_pos_left _ hn))

end VASS.Ordinary.Raw
