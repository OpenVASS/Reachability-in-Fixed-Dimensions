import Proofs.Upper.LineBound.Compact
import Proofs.Upper.Mixed.Product
import Proofs.Upper.Strip.Theorem
import Statements.Pointed

namespace VASS.Ordinary.Raw.Plane

open Linear.Ordered Linear.Grouping

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

open Store

theorem strip_compact (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : cycleRank G ≤ 2) (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hi : Live G i) (hx : x.stock i ≤ B) (hs : Strip G x w i B)
    (hN : 0 < N) (hn : d ≤ N)
    (hb : Line.dataSize (Line.lineSize (graphSize (L+B))) ≤ 2^N) :
    Compact G x y N R := by
  let Q := capacity (L+B)
  let f := Eliminate.unit i
  let M := graphSize (L+B)
  have hL : L ≤ M := (Nat.le_add_right L B).trans (Nat.le_add_right ..)
  have h₁ : (product G f Q).length ≤ M :=
    (length_bound ..).trans ((Nat.mul_le_mul_right _ (hl.trans (Nat.le_add_right L B))).trans
      (Nat.le_add_left ..))
  have h₂ : BoundUpdates (product G f Q) M :=
    fun _ h j => (hv _ (edge_facts h).1 j).trans hL
  have hbox := in_box hd hl hv hw hr hx hs
  obtain ⟨u,hu,_⟩ := forward hw hbox
  obtain ⟨A,hA,hg'⟩ := compact_line _ _ _ _ M N R (hd.trans hL) h₁ h₂ (stored hg hi Q)
    hu hN hn hb
  have hx' : x.stock i ≤ Q := by simpa using hbox.start
  have hy' : y.stock i ≤ Q := by simpa using hbox w [] y (List.append_nil _).symm hw
  refine ⟨A,hA,?_⟩
  intro v he hv
  obtain ⟨a,ha⟩ := hg' v he hv
  have hh : Run G (forget Q (atStock (Exchange.up i Q x) (A.input v)))
      (a.map (project Q)) (forget Q (atStock (Exchange.up i Q y) (A.output v))) :=
    MultiStore.down_run (G := G) (fs := [Eliminate.unit i]) (B := Q)
      (List.Subset.refl _) ha
  rw [Exchange.erase hx',Exchange.erase hy'] at hh
  exact ⟨_,hh⟩

end VASS.Ordinary.Raw.Plane
