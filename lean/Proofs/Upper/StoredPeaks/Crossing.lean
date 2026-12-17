import Proofs.Upper.StoredPeaks.Portions

/-! Preserve the cut at the end of a crossing visit and its old marking. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace WordCut

theorem exit_peak (hj : Slot G J) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hx : L ≤ N) (hu : Travel.Below W (marking J.start) J.word U) :
    ∃ Y : Site d, Y.Ready (L + visitCap d N L) ∧ Y.graph ⊆ G ∧ Y.test = W ∧
      Y.pc = J.finish.pc ∧ Y.old = marking J.finish ∧
      Matched J.word (residual d N L U * L) [Y] := by
  have hL := hj.length_le.trans hl
  have hf : BoundUpdates J.graph L := fun a ha => hv _ (hj.sub ha)
  obtain ⟨w,bs,hp,hw,hb⟩ := recover_blocks _ _ _ _ _ _ _ _ (hL.trans hx) hf hj.run.walk
    (Placement.limit hu hj.run)
  let v := liftRow (effect bs.flatten)
  have hc : Committed J.graph W ∅ J.finish.pc (marking J.finish) (visitCap d N L) v :=
    Pool.flatten (A := Backed J.graph W ∅ J.finish.pc (marking J.finish) (visitCap d N L)) bs
      (fun _ h => exit_backed hj (hL.trans hx) (hb _ h))
  let Y : Site d := ⟨J.graph,W,J.finish.pc,marking J.finish,v,∅⟩
  have hy : Y.Ready (L + visitCap d N L) :=
    ⟨hL.trans (Nat.le_add_right ..),fun _ ha i => (hf _ ha i).trans (Nat.le_add_right ..),
      fun _ _ => Int.natCast_nonneg _,.inr ⟨Finset.empty_subset _,hc.enlarge (Nat.le_add_left ..)⟩⟩
  refine ⟨Y,hy,hj.sub,rfl,rfl,rfl,Matched.tiny (by simp) ?_⟩
  intro i
  have hs : w ⊆ J.graph :=
    (List.append_subset.mp hp.symm.subset).1.trans hj.run.walk.subset
  have h₁ := (effect_bound hs i L (fun _ h => hf _ h i)).trans (Nat.mul_le_mul_right _ hw)
  have he : |effect w i| ≤ (residual d N L U * L : ℕ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h₁
  simp only [Y,billSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [effect_perm hp,effect_append]
  unfold v
  rw [liftRow,Int.cast_add,add_sub_cancel_right]
  exact_mod_cast he

end WordCut

theorem WordCut.peaks (he : A.word = (u ++ J.word) ++ v)
    (hu : Run G A.start u J.start)
    (hp : Portions G B A.start.pc J.start.pc (marking A.start) u A.waiting F ps)
    (hj : Slot G J)
    (hh : ∀ i ∈ A.waiting, Reaches (marking A.start) (u ++ J.word) i T)
    (hl : Placed G A.waiting M ps l) (hy : Y.Ready M) (hg : Y.graph ⊆ G)
    (hw : Y.test = A.waiting) (hy' : Y.pc = J.finish.pc) (ho : Y.old = marking J.finish)
    (hm : Placement G A.waiting ∅ M J.finish v A.finish m) :
    AtPeaks G A M T 0 A.word.length (l ++ Y::m) := by
  have hx := hu.append hj.word
  have h₁ : AtPeaks G A M T 0 u.length l :=
    hp.peaks hl (u := []) (v := J.word++v) (.nil _) rfl rfl
      (by simpa only [List.nil_append,List.append_assoc] using he) (by simp)
  have h₂ := hm.peaks (T := T) hx (v := []) (by simpa using he)
    (fun i hi => .peak (hh i (Finset.mem_sdiff.mp hi).1))
  have ht : A.word.take (u++J.word).length = u++J.word := by rw [he,List.take_left]
  rw [← he] at h₂
  refine h₁.append (.cons (k := (u++J.word).length) (by simp) (by rw [he]; simp)
    ⟨hy,hg,hw,⟨J.finish,by rwa [ht],hy',ho⟩,?_⟩ h₂)
  rw [ht]
  exact fun i hi => .peak (hh i (Finset.mem_sdiff.mp hi).1)

open Budget

theorem peak_crossing : PeakCrossing := by
  obtain ⟨c,hc⟩ := selection_visits
  obtain ⟨b,hb⟩ := WordCut.cost
  refine ⟨c+b+2,?_⟩
  intro d G H A L s h U r B T hd hl hv hg ha hr h M E
  obtain ⟨u,v,J,F,he,hu,hj,hf,hB,hR,hh⟩ := h
  let X := selectionCost c r 1 (L+s+B)
  have hX : L ≤ X := (show L ≤ L+s+B+c by omega).trans (selectionCost.ge ..)
  let N := storedSize d L X
  have hN : L ≤ N := Nat.le_mul_of_pos_right _ (pow_pos (Store.positive _) _)
  obtain ⟨K,ps,hp,hn,_,_⟩ := hc G H A.waiting F _ _ _ L s B r hd hl hv hg hf hu ha.entry hB hr hR
  have hcard : A.waiting.card ≤ d := by simpa using Finset.card_le_univ A.waiting
  have hn' : ps.length ≤ d+1 := by omega
  have hrun := hu.append hj.word
  obtain ⟨z,hz,hv'⟩ := (show Run G A.start ((u ++ J.word) ++ v) A.finish from he ▸ ha.run).cut
  rw [hz.unique hrun] at hv'
  have hU := ha.below
  rw [he] at hU
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := hp.place hu rfl rfl (Finset.Subset.refl _)
    (Placement.init (Placement.init hU)) hl hv
  obtain ⟨Y,hy,hg',hy',hy'',ho,hY⟩ := WordCut.exit_peak hj hl hv hN
    (Placement.next (Placement.init hU) hu)
  obtain ⟨m,hm,hm',hm''⟩ := pool_route G A.waiting ∅ _ _ _ L X U hl hv hv'
    (Finset.empty_subset _) (by simp [Travel.Below]) (Placement.next hU hrun)
  obtain ⟨h₁,h₂⟩ := hb d L X U hd hX
  have h₁' := h₁.trans (selectionCost.compose hr le_rfl le_rfl)
  have h₃ : max X U ≤ selectionCost c r 1 (L+s+B+U) :=
    max_le (selectionCost.mono le_rfl le_rfl le_rfl (Nat.le_add_right ..))
      ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..)))
  have h₂' := (h₂.trans (elementary_mono b h₃)).trans (selectionCost.compose hr le_rfl le_rfl)
  have hr' : routeCap d L X ≤ M := by
    unfold M
    omega
  have hs : L + visitCap d N L ≤ M := le_trans (Nat.add_le_add_right (Nat.le_add_right L (N+1)) _) hr'
  refine ⟨l ++ Y::m, WordCut.peaks he hu hp hj hh (hl₁.increase hr')
    (hy.increase hs) hg' hy' hy'' ho (hm.increase hr'),?_,?_⟩
  · have : l.length ≤ (d+1)*(storedSize d L X+1) := hl₂.trans (Nat.mul_le_mul_right _ hn')
    rw [List.length_append,List.length_cons]
    unfold M
    omega
  · rw [he, List.append_assoc]
    apply (hl₃.append (hY.append hm'')).enlarge
    rw [← Nat.add_assoc]
    exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hn') _) _).trans h₂'

end VASS.Ordinary.Raw.Terminal
