import Statements.SelectionPart
import Proofs.Upper.SelectionStore.Theorem
import Proofs.Upper.ProjectedPart.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y s h U E : ℕ} {G w u v t : List (Arc d)}
    {W J S : Finset (Fin d)} {x : Row d} {H : Space d} {C : Chunk d}

open Budget Function

namespace selectionCost

theorem mono (hc : a ≤ b) (hr : p ≤ r) (hk : m ≤ k) (hx : X ≤ Y) :
    selectionCost a p m X ≤ selectionCost b r k Y :=
  iter_both hr (Nat.mul_le_mul hc hk) (Nat.add_le_add hx hc)

theorem ge (c r k x) : x+c ≤ selectionCost c r k x := grow ..

theorem pad (hr : 2 ≤ r) (hk : 1 ≤ k) (hc : a ≤ c) :
    elementary a X ≤ selectionCost c r k X :=
  iter_both hr (hc.trans (Nat.le_mul_of_pos_right _ hk)) (Nat.add_le_add_left hc _)

theorem compose (hr : 2 ≤ r) (hk : 1 ≤ k) (hc : a+b+2 ≤ c) :
    elementary b (selectionCost a r k X) ≤ selectionCost c r k X := by
  let Z := selectionCost a r k (X+(c-a))
  have hz : X+c ≤ Z := by
    have h := ge a r k (X+(c-a))
    unfold Z
    omega
  have hX : selectionCost a r k X ≤ Z :=
    mono le_rfl le_rfl le_rfl (Nat.le_add_right ..)
  have hb := plain_paid hr (t := Z) (by omega : b ≤ Z) (le_refl _) hX le_rfl
  apply hb.trans
  unfold Z selectionCost
  rw [← iterate_add_apply]
  apply iter_both (le_refl r) _ (by omega)
  have h' : b+2 ≤ (b+2)*k := Nat.le_mul_of_pos_right _ hk
  rw [Nat.add_comm _ (a*k)]
  exact (Nat.add_le_add_left h' _).trans (by rw [← Nat.add_mul];gcongr;omega)

end selectionCost

end VASS.Ordinary.Raw.Terminal
