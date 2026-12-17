import Proofs.Upper.OuterNative.Chain
import Proofs.Upper.OuterGroups.Low
import Proofs.Upper.Reported.Theorem

/-! A reported product can have many components. Keep the support
of the lifted run as one visit and defer the component split. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Chain

variable {d L P U K n m r q l M R E X Y : ℕ} {F Z : Journey d}
  {G w : List (Arc d)} {x y z : Config d} {H : Space d} {J : Finset (Fin d)}
  {A : Middle d} {s t : Chain d} {T : Track d l} {I : Panel d l q}
  {f : Fin l → Row d} {a : Fin l → Fin q → ℕ}

theorem native_product (ht : T.Realizes G x w y I.stem.space P)
    (hd : dimension I.stem.space ≤ cycleRank G) (he : dimension I.stem.space = r+1)
    (hr : I.Reported T.history M R E a f) (hk : productCost d l M R E P ≤ K)
    (i : Fin l) :
    ∃ W, NativeReplacement G (T.visit i).start (T.visit i).finish r K 1 (.visit W) := by
  obtain ⟨Z,hz⟩ := (hr.store i).2
  have hb : Panel.boxSize d l M R E (T.visit i).graph.length ≤ price d l M R E P :=
    Journey.store_budget (ht.length i)
  have hw : Store.width (Panel.boxSize d l M R E (T.visit i).graph.length) ≤
      Store.width (price d l M R E P) := Nat.succ_le_succ (Nat.mul_le_mul_left _ hb)
  have hsize : Z.graph.length ≤ K :=
    hz.size.trans ((Nat.mul_le_mul_left _ hw).trans ((Nat.le_add_left ..).trans hk))
  have hL : 2^M ≤ K := (Nat.le_add_right ..).trans hk
  let W := support Z.start Z.word Z.finish
  have hsub : W.graph ⊆ Z.graph := fun _ ha => hz.run.subset (List.mem_dedup.mp ha)
  have hu : Used W K := used_support hz.run hsize (fun e h i => (hz.steps e h i).trans hL)
  have hlt := hz.rank _ hsub
  refine ⟨W,native_visit hu (by omega) ⟨hz.start,hz.finish,?_,?_⟩⟩
  · intro j hj
    rw [above,if_neg (not_le.mpr (hlt.trans (hd.trans_lt hj)))]
  · rintro b c k ⟨v,hv,hl⟩
    obtain ⟨u,hu,hn⟩ := hz.project b c k ⟨v,hv.mono hsub,hl⟩
    exact ⟨_,hu.mono (ht.sub i),hn⟩

theorem native_suffix (ht : T.Realizes G x w y H P) (hu : BoundUpdates G K)
    (ho : ∀ i, ∃ W, NativeReplacement G (T.visit i).start (T.visit i).finish r K 1 (.visit W))
    (n : ℕ) (i : Fin l) (hn : l ≤ i.val+n) :
    ∃ s, NativeReplacement G (T.visit i).start y r K (2*n) s := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨W,hw⟩ := ho i
    have h := hw.join (native_bridge (ht.cross i) (ht.short i) hu)
    by_cases he : i.val+1 = l
    · have hend : T.point i.succ = y := (congrArg T.point (Fin.ext he)).trans ht.last
      rw [hend] at h
      exact ⟨_,h.more (by omega)⟩
    · let j : Fin l := ⟨i.val+1,by omega⟩
      have hnext : T.point i.succ = (T.visit j).start := (ht.start j).symm
      rw [hnext] at h
      obtain ⟨s,hs⟩ := ih j (by change l ≤ i.val+1+n; omega)
      exact ⟨_,(h.join hs).more (by omega)⟩

theorem native_reported (ht : T.Realizes G x w y I.stem.space P)
    (hd : dimension I.stem.space ≤ cycleRank G) (he : dimension I.stem.space = r+1)
    (hu : BoundUpdates G K) (hr : I.Reported T.history M R E a f)
    (hk : productCost d l M R E P ≤ K) :
    ∃ s, NativeReplacement G x y r K (2*l) s := by
  let i : Fin l := ⟨0,ht.pos⟩
  have h := native_suffix ht hu (native_product ht hd he hr hk) l i (Nat.le_add_left ..)
  have hi : (T.visit i).start = x := (ht.start i).trans ht.first
  rwa [hi] at h

end VASS.Ordinary.Raw.Terminal.Outer
