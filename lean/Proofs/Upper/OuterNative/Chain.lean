import Statements.OuterNative
import Proofs.Upper.OuterGroups.Blocks

/-! Join subchains at their common stock. Each thin side and each
unsplit supported visit accounts for at most one new interval. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Chain

variable {d L P U K n m r q l M R E X Y : ℕ} {F Z : Journey d}
  {G w : List (Arc d)} {x y z : Config d} {H : Space d} {J : Finset (Fin d)}
  {A : Middle d} {s t : Chain d} {T : Track d l} {I : Panel d l q}
  {f : Fin l → Row d} {a : Fin l → Fin q → ℕ}

theorem NativeReplacement.join (hs : NativeReplacement G x y r K n s)
    (ht : NativeReplacement G y z r K m t) :
    NativeReplacement G x z r K (n+m) (s.join t) :=
  ⟨⟨hs.represents.last.trans ht.represents.first.symm,hs.ready,ht.ready⟩,
    Chain.bind hs.represents ht.represents,Nat.add_le_add hs.leaves ht.leaves,
    Nat.add_le_add hs.high ht.high⟩

theorem NativeReplacement.more (h : NativeReplacement G x y r K n s) (hn : n ≤ m) :
    NativeReplacement G x y r K m s :=
  ⟨h.ready,h.represents,h.leaves.trans hn,h.high.trans hn⟩

theorem native_visit (hu : Used Z K) (hr : cycleRank Z.graph ≤ r)
    (hp : (Chain.visit Z).Represents G x y) :
    NativeReplacement G x y r K 1 (.visit Z) := by
  refine ⟨⟨hu,hr⟩,hp,le_rfl,?_⟩
  rw [above]
  split <;> omega

theorem native_child (h : Child F H L M s) (hp : s.Represents F.graph x y)
    (hd : dimension H = r+1) (hm : M ≤ K) :
    NativeReplacement F.graph x y r K 1 s := by
  cases s with
  | visit Z =>
    obtain ⟨V,_,he,hu,hs,_⟩ := h
    exact native_visit (hu.enlarge hm) ((dim_le hs).trans (by omega)) hp
  | bridge a b =>
    change a = b at h
    subst b
    exact ⟨fun i => by simp,hp,le_rfl,Nat.zero_le _⟩
  | join s t => exact False.elim h

theorem native_bridge (h : Run G x w y) (hl : w.length ≤ 1) (hu : BoundUpdates G K) :
    NativeReplacement G x y r K 1 (.bridge x.stock y.stock) := by
  obtain ⟨hs,hp⟩ := bridge (H := ⊥) h hl hu
  exact ⟨hs,hp,le_rfl,Nat.zero_le _⟩

end VASS.Ordinary.Raw.Terminal.Outer
