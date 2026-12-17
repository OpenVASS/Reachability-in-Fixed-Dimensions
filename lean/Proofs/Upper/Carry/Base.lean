import Statements.Carry
import Proofs.Upper.OuterLayer.Four
import Proofs.Upper.MixedRoute.Call
import Proofs.Upper.MixedTree.Theorem

/-! No bound is needed on the internal stocks at either end of an
inherited interval. Its proposal will be made at the terminal call. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Bounds Linear

theorem carry_base : CarryBase := by
  obtain ⟨c,hc⟩ := common_call
  have h := elementary_start (id : ℕ → ℕ)
  have p := (((Within.const 3).mul h).add (.const 3))
  obtain ⟨a,ha⟩ := ((p.add p).add (p.mul p)).elementary c
  refine ⟨a,?_⟩
  intro d L α F t ht
  obtain ⟨A,n,B,hg,he,hproj⟩ :=
    Tree.flatten (Tree.ready_four.mp ht.ready) ht.pos ht.dim ht.size ht.first ht.last
  let X := 3*L+3
  let s := size X X
  refine ⟨elementary c s,ha L,X,s,by unfold X; omega,
    (Nat.le_add_right ..).trans (Nat.le_add_right ..),
    (Nat.le_add_right ..).trans (elementary_ge _ _),?_⟩
  intro prov
  apply hproj
  apply hc A B X X hg
  intro i
  rw [he i]
  exact prov _ (List.get_mem _ _)

end VASS.Ordinary.Raw.Terminal.Mixed
