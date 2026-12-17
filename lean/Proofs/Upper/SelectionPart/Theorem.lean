import Proofs.Upper.SelectionPart.Place

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y s h U E : ℕ} {G w u v t : List (Arc d)}
    {W J S : Finset (Fin d)} {x : Row d} {H : Space d} {C : Chunk d}

open Budget Function

theorem selection_part : SelectionPart := by
  obtain ⟨c,hc⟩ := selection_store
  obtain ⟨b,hb⟩ := Placed.cost_ceiling
  refine ⟨c+1+b+2,?_⟩
  intro d G A L s h U r k hd hl hv ha hr hk hp
  let Z := L+s+(c+1)
  let X := F r Z
  let B := selectionCost (c+1) r k (L+s)
  have hZ : L+1 ≤ Z := by unfold Z;omega
  have hz : Z ≤ X := le_F ..
  have hh := hc G A.waiting A.start.pc A.finish.pc (marking A.start) A.word G.length L r X le_rfl hv hr
    (by omega) (by omega) (by omega)
    ((F_two_mul (by omega : G.length ≤ Z) (by omega : L ≤ Z)).trans (F_index hr _))
    (by unfold Z at *;omega) ha.run.walk (actual ha.run (fun _ _ => rfl))
    (fun _ h => Int.ofNat_le.mpr ((ha.entry _ h).trans (by unfold Z at *;omega)))
  have hB : (F r)^[c*k] X ≤ B := by
    unfold B selectionCost X Z
    rw [Nat.add_mul,one_mul,iterate_add_apply]
    exact iter_both (le_refl r) le_rfl (iterate_nat_le (le_F r) hk _)
  have hs : WithinCuts G A.waiting A.start.pc A.finish.pc (marking A.start) A.word B := by
    rcases hp with h|⟨h,hk'⟩
    · exact (hh.1 h).grow ((iter_both (le_refl r) (Nat.le_mul_of_pos_right _ hk) le_rfl).trans hB)
    exact (hh.2 h).grow ((iter_both (le_refl r) (Nat.mul_le_mul_left c hk') le_rfl).trans hB)
  have hLB : L ≤ B := (Nat.le_add_right L s).trans
    ((Nat.le_add_right ..).trans (selectionCost.ge ..))
  obtain ⟨h₁,h₂⟩ := hb d L B U hd hLB
  apply WithinCuts.select ha hl hv hs
  · exact h₁.trans (selectionCost.compose hr hk le_rfl)
  · have h₃ : max B U ≤ selectionCost (c+1) r k (L+s+U) :=
      max_le (selectionCost.mono le_rfl le_rfl le_rfl (Nat.le_add_right ..))
        ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..)))
    exact (h₂.trans (elementary_mono b h₃)).trans (selectionCost.compose hr hk le_rfl)

end VASS.Ordinary.Raw.Terminal
