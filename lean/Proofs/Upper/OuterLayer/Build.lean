import Statements.OuterLayer
import Proofs.Upper.MixedTree.Weight

/-! Only the visits of the last rank are kept as labels. A local split
preserves the rank test and projects at arbitrary stocks. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

structure Exposes (r P K q : ℕ) (s : Chain d) (t : Tree d (Last d)) : Prop where
  ready : t.ReadyAt Last.visit r K
  valid : ∀ z ∈ t.items, z.Valid r P K
  first : (t.body Last.visit).first = s.first
  last : (t.body Last.visit).last = s.last
  rank : ∀ i, Chain.above i s = 0 → Chain.above i (t.body Last.visit) = 0
  project : ∀ x y k, (t.body Last.visit).Exec x y k → s.Exec x y k
  size : (t.body Last.visit).size ≤ s.size*(2*K+1)
  count : t.items.length = Chain.above r s
  unknown : t.weight Last.unknown = q

variable {p q : ℕ}

theorem Exposes.join (hs : Exposes r P K p s u) (ht : Exposes r P K q t v)
    (he : s.last = t.first) : Exposes r P K (p+q) (s.join t) (u.join v) := by
  have ha := hs.last.trans (he.trans ht.first.symm)
  refine ⟨⟨ha,hs.ready,ht.ready⟩,?_,hs.first,ht.last,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [Tree.items] at hz
    exact (List.mem_append.mp hz).elim (hs.valid z) (ht.valid z)
  · intro i hi
    rw [Chain.above] at hi
    rw [Tree.body,Chain.above,hs.rank i (by omega),ht.rank i (by omega)]
  · rintro x y k ⟨z,i,j,hi,hj,hij⟩
    exact ⟨z,i,j,hs.project _ _ _ hi,ht.project _ _ _ hj,hij⟩
  · rw [Tree.body,Chain.size,Chain.size,Nat.add_mul]
    exact Nat.add_le_add hs.size ht.size
  · rw [Tree.items,List.length_append,hs.count,ht.count,Chain.above]
  · rw [Tree.weight_join,hs.unknown,ht.unknown]

theorem Exposes.high (z : Last d) (hz : z.Valid r P K) :
    Exposes r P K z.unknown (.visit z.visit) (.high z) := by
  refine ⟨True.intro,?_,rfl,rfl,fun _ h => h,fun _ _ _ h => h,?_,?_,Tree.weight_high ..⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hz
  · simp [Tree.body,Chain.size]
  · simp [Tree.items,Chain.above,hz.2.1]

theorem Exposes.finish (hs : Exposes r P K q s u) (hp : s.Represents G x y)
    (hn : s.size ≤ n) (hh : Chain.above r s ≤ h) : Layer G x y r P K n h q u := by
  refine ⟨hs.ready,hs.valid,?_,hs.size.trans (Nat.mul_le_mul_right _ hn),
    hs.count.le.trans hh,hs.unknown.le⟩
  exact ⟨hs.first.trans hp.first,hs.last.trans hp.last,fun i hi => hs.rank i (hp.rank i hi),
    fun x y k he => hp.project _ _ _ (hs.project x y k he)⟩

end VASS.Ordinary.Raw.Terminal.Outer
