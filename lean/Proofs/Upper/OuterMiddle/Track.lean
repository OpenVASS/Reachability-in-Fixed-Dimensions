import Proofs.Upper.OuterMiddle.Split
import Proofs.Upper.Reported.Theorem

/-! A price report is enough at the last rank before the lower
call. Use the separate store in each visit and keep every bridge. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y q n b : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

variable {m : Fin l → Fin r → ℕ}

theorem ordinary_product (ht : T.Realizes G x w y I.stem.space P)
    (hd : dimension I.stem.space ≤ cycleRank G)
    (hr : I.Reported T.history M R E m g)
    (hk : productCost d l M R E P ≤ K) (i : Fin l) :
    OrdinaryPart G (T.visit i).start (T.visit i).finish (dimension I.stem.space) K 1 := by
  obtain ⟨Z,hz⟩ := (hr.store i).2
  have hb : Panel.boxSize d l M R E (T.visit i).graph.length ≤ price d l M R E P :=
    Journey.store_budget (ht.length i)
  have hw : Store.width (Panel.boxSize d l M R E (T.visit i).graph.length) ≤
      Store.width (price d l M R E P) := Nat.succ_le_succ (Nat.mul_le_mul_left _ hb)
  have hsize : Z.graph.length ≤ K :=
    hz.size.trans ((Nat.mul_le_mul_left _ hw).trans ((Nat.le_add_left ..).trans hk))
  have he : 2^M ≤ K := (Nat.le_add_right ..).trans hk
  have hlt := hz.rank _ (List.Subset.refl _)
  refine ordinary_visit hz.run hsize (fun a ha j => (hz.steps a ha j).trans he)
    hlt ⟨hz.start,hz.finish,?_,?_⟩
  · intro j hj
    rw [above,if_neg (not_le.mpr (hlt.trans (hd.trans_lt hj)))]
  · intro a b k h
    obtain ⟨u,hu,hl⟩ := hz.project a b k h
    exact ⟨u,hu.mono (ht.sub i),hl⟩

theorem ordinary_suffix (ht : T.Realizes G x w y H P) (hu : BoundUpdates G K)
    (ho : ∀ i, OrdinaryPart G (T.visit i).start (T.visit i).finish (dimension H) K 1)
    (n : ℕ) (i : Fin l) (hn : l ≤ i.val+n) :
    OrdinaryPart G (T.visit i).start y (dimension H) K (2*n) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have h := (ho i).join (ordinary_bridge (ht.cross i) (ht.short i) hu)
    by_cases he : i.val+1 = l
    · have hend : T.point i.succ = y := (congrArg T.point (Fin.ext he)).trans ht.last
      rw [hend] at h
      exact h.more (by omega)
    · let j : Fin l := ⟨i.val+1,by omega⟩
      have hnext : T.point i.succ = (T.visit j).start := (ht.start j).symm
      rw [hnext] at h
      exact (h.join (ih j (by change l ≤ i.val+1+n; omega))).more (by omega)

theorem ordinary_track (ht : T.Realizes G x w y I.stem.space P)
    (hd : dimension I.stem.space ≤ cycleRank G)
    (hu : BoundUpdates G K) (hr : I.Reported T.history M R E m g)
    (hk : productCost d l M R E P ≤ K) :
    OrdinaryPart G x y (dimension I.stem.space) K (2*l) := by
  let i : Fin l := ⟨0,ht.pos⟩
  have he : (T.visit i).start = x := (ht.start i).trans ht.first
  have h := ordinary_suffix ht hu (ordinary_product ht hd hr hk) l i (Nat.le_add_left ..)
  rwa [he] at h

end VASS.Ordinary.Raw.Terminal.Outer
