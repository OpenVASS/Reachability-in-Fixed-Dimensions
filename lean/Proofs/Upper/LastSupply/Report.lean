import Proofs.Upper.LastSupply.Chain
import Proofs.Upper.OuterNative.Chain
import Proofs.Upper.Reported.Theorem

/-! At a short original interval, store each reported price
separately. Its nonnegative cycle costs make the control projection
injective in every new component. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Linear Linear.Ordered Linear.Grouping Bounds Outer

variable {d r b L K N P M R E U l n m q : ℕ} {F Z : Journey d} {H : Space d} {s t : Chain d}
  {G w : List (Arc d)} {x y z : Config d} {A : Middle d} {T : Track d l} {I : Panel d l q}
  {f : Fin l → Row d} {a : Fin l → Fin q → ℕ}

theorem product_piece (ht : T.Realizes G x w y I.stem.space P)
    (hd : dimension I.stem.space ≤ cycleRank G) (he : dimension I.stem.space = r+1)
    (hr : I.Reported T.history M R E a f) (hk : productCost d l M R E P ≤ K)
    (i : Fin l) :
    Piece r P K 1 G (T.visit i).start (T.visit i).finish := by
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
  have hg := show W.graph ⊆ Store.product (T.visit i).graph (f i)
      (Panel.boxSize d l M R E (T.visit i).graph.length) from hz.graph ▸ hsub
  have hl : LocalBound W P := by
    refine ⟨fun e ha j => (ht.updates i (Store.project _ e)
      (Store.edge_facts (hg ha)).1 j),?_⟩
    intro Q hq J hj
    exact (hj.embed_sub (hq.trans hg) (hr.store i).1.sign).2.2.1.trans (ht.length i)
  refine ⟨.visit W,⟨hu,by omega,fun _ => .inr (.inl hl)⟩,⟨hz.start,hz.finish,?_,?_⟩,le_rfl⟩
  · intro j hj
    rw [Chain.above,if_neg (not_le.mpr (hlt.trans (hd.trans_lt hj)))]
  · rintro b c k ⟨v,hv,hl⟩
    obtain ⟨u,hu,hn⟩ := hz.project b c k ⟨v,hv.mono hsub,hl⟩
    exact ⟨_,hu.mono (ht.sub i),hn⟩

theorem suffix_piece (ht : T.Realizes G x w y H P) (hu : BoundUpdates G K)
    (ho : ∀ i, Piece r P K 1 G (T.visit i).start (T.visit i).finish)
    (n : ℕ) (i : Fin l) (hn : l ≤ i.val+n) :
    Piece r P K (2*n) G (T.visit i).start y := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hb := native_bridge (r := r) (ht.cross i) (ht.short i) hu
    have h := (ho i).join (m := 1) (z := T.point i.succ)
      ⟨.bridge (T.visit i).finish.stock (T.point i.succ).stock,hb.ready,hb.represents,hb.leaves⟩
    by_cases he : i.val+1 = l
    · have hend : T.point i.succ = y := (congrArg T.point (Fin.ext he)).trans ht.last
      rw [hend] at h
      exact h.enlarge le_rfl (by omega)
    · let j : Fin l := ⟨i.val+1,by omega⟩
      have hnext : T.point i.succ = (T.visit j).start := (ht.start j).symm
      rw [hnext] at h
      have hs := ih j (by change l ≤ i.val+1+n; omega)
      exact (h.join hs).enlarge le_rfl (by omega)

theorem reported_piece (ht : T.Realizes G x w y I.stem.space P)
    (hd : dimension I.stem.space ≤ cycleRank G) (he : dimension I.stem.space = r+1)
    (hu : BoundUpdates G K) (hr : I.Reported T.history M R E a f)
    (hk : productCost d l M R E P ≤ K) :
    Piece r P K (2*l) G x y := by
  let i : Fin l := ⟨0,ht.pos⟩
  have h := suffix_piece ht hu (product_piece ht hd he hr hk) l i (Nat.le_add_left ..)
  have hi : (T.visit i).start = x := (ht.start i).trans ht.first
  rwa [hi] at h

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
