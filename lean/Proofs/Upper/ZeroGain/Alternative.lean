import Proofs.Upper.ZeroGain.Supports
import Proofs.Upper.Gains.Inventory
import Proofs.Upper.SparseGain.Marker

/-! A discrete proof of the separating price. Every old return splits
into covered blocks, so a price valid on the finite list works on all
old returns. The reverse implication uses integral amplification. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}


theorem covered_cost {f : Row d} (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (h : ∀ b, Covered G p C (blockSize d L V) b → 0 ≤ cost f b)
    (hq : SameComponent G p q) (hw : Walk G q w q) (hz : Restores C w) :
    0 ≤ cost f w := by
  obtain ⟨bs,hb,hs⟩ := (small_circulations G q w C L V hl hv hw hz).1
  have he : ∀ b ∈ bs, 0 ≤ cost f b := by
    intro b hm
    exact h b ⟨hs _ hm,q,w,hq,hw,hz,fun _ ha =>
      hb.symm.subset (List.mem_flatten.mpr ⟨b,hm,ha⟩)⟩
  rw [cost_perm f hb]
  clear hb hs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons,cost_append]
    exact add_nonneg (he _ List.mem_cons_self)
      (ih fun _ ha => he _ (List.mem_cons_of_mem _ ha))

theorem zero_alternative : ZeroAlternative := by
  intro d G p L V C U hl hv
  let B := blockSize d L V
  obtain ⟨l,h⟩ := covered_list G p C B
  let A := fun (j : Fin l.length) (i : U) => effect (l.get j) i
  have hs (j) := (h _).mp (l.get_mem j)
  have hf : Linear.Fits (B*V) A := by
    intro j i
    have hb := (hs j).1
    exact (effect_bound hb.sub i V (fun _ ha => hv _ ha _)).trans
      (Nat.mul_le_mul_right _ hb.length)
  rcases Linear.polynomial_alternative A (B*V) hf with ⟨x,hx,_⟩ | ⟨y,hy,hb⟩
  · left
    apply supply_of_gain (bs := Gain.inventory l.get x) (B := B)
    · intro b hm
      obtain ⟨j,rfl⟩ := Gain.member hm
      exact hs j
    · intro i hi
      change 0 < oriented false (effect (Gain.inventory l.get x).flatten i)
      rw [Gain.read_inventory]
      exact hx ⟨i,hi⟩
  · right
    obtain ⟨i,hi⟩ := hy.1
    have hd : Fintype.card U ≤ d := by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ _).trans (Fintype.card_fin d).le
    have hm : Linear.minorSize (Fintype.card U) (B*V) ≤ priceSize d L V := by
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right (B*V+1) (Nat.succ_le_succ hd)) _).trans
        (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hd)
    refine ⟨onSet U y,⟨⟨i,by simpa [onSet] using hi⟩,fun j hj => by simp [onSet,hj],
      onSet_bounded (hb.mono hm),?_⟩⟩
    refine fun _ _ hq hw hz => covered_cost hl hv ?_ hq hw hz
    intro b hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((h b).mpr hg)
    rw [show true = !false from rfl,opposite_cost,onSet_read]
    exact neg_nonneg.mpr (hy.2 j)

end VASS.Ordinary.Travel
