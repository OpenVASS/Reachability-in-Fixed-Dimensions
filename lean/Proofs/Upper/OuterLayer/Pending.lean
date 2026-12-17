import Proofs.Upper.OuterLayer.Separate

/-! A proper middle of codimension one contributes exactly one unknown
level. The sides can contain only prescribed levels. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

theorem Pending.layer (hp : Pending F A H C L P M s t) (hr : dimension H = r+1) :
    ∃ u, Layer F.graph F.start F.finish r P (L+M) 3 3 1 u ∧
      u.weight Last.unknown = 1 := by
  obtain ⟨u,hu⟩ := hp.left.expose (P := P) hr
  obtain ⟨v,hv⟩ := hp.right.expose (P := P) hr
  have hk : cycleRank A.core.graph = r := Nat.add_right_cancel (hp.rank.trans hr)
  have ha : Last.Valid ⟨A.core,false⟩ r P (L+M) :=
    ⟨hp.core.used.enlarge (Nat.le_add_right ..),hk,hp.localSize⟩
  obtain ⟨hl,hz,_⟩ := hp.sides.compose _ hp.core.represents
  have h := hu.join ((Exposes.high _ ha).join hv hz) hl
  have he := hp.high
  rw [hr,Nat.add_sub_cancel] at he
  exact ⟨_,h.finish hp.represents hp.leaves he,h.unknown⟩

theorem Layer.more {p q j : ℕ} (hs : Layer G x y r P K n h p u)
    (hh : h ≤ j) (hp : p ≤ q) : Layer G x y r P K n j q u :=
  ⟨hs.ready,hs.valid,hs.represents,hs.leaves,hs.count.trans hh,hs.unknown.trans hp⟩

end VASS.Ordinary.Raw.Terminal.Outer
