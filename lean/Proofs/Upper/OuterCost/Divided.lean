import Statements.OuterDivided
import Proofs.Upper.OuterGroups.Theorem

/-! The two thin sides meet at the old cut. Each projection
can also use the new intermediate stock chosen by a chain execution. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

namespace Outer

variable {d L U K n m a b : ℕ} {F : Journey d} {H : Space d}
  {G w : List (Arc d)} {x y z : Config d} {s t : Chain d}

theorem sideCount_le (w : List (Arc d)) : sideCount w ≤ 1 := by
  cases w <;> simp [sideCount]

theorem Replacement.join (hs : Replacement G x y H K n a s)
    (ht : Replacement G y z H K m b t) :
    Replacement G x z H K (n+m) (a+b) (s.join t) :=
  ⟨⟨hs.represents.last.trans ht.represents.first.symm,hs.ready,ht.ready⟩,
    Chain.bind hs.represents ht.represents,
    Nat.add_le_add hs.leaves ht.leaves,Nat.add_le_add hs.high ht.high⟩

theorem thin_side (hf : Framed F H L) (h : Run F.graph x w y)
    (hp : ∃ s, Child F H L K s ∧ s.Represents F.graph x y) :
    ∃ s, ThinSide F x w y H L K s := by
  cases w with
  | nil =>
    cases h
    exact ⟨.bridge x.stock x.stock,rfl,fun _ => rfl,⟨fun i => by simp,idle _ _,le_rfl,le_rfl⟩⟩
  | cons e w =>
    obtain ⟨s,hs,hr⟩ := hp
    obtain ⟨hu,hn,hh⟩ := child hs hf le_rfl
    exact ⟨s,hs,by simp,hu,hr,hn,hh⟩

end Outer

theorem outer_divided : OuterDivided := by
  obtain ⟨a,ha⟩ := thin_store
  refine ⟨a,?_⟩
  intro d L U F H J hd hf hj K
  have part := (ha F J H L U hd hf.used hf.space hj).1
  have sides (u v z) (hw : F.word = u ++ v)
      (hu : Run F.graph F.start u z) (hv : Run F.graph z v F.finish)
      (hl : Thin F.graph J F.start u U) (hr : Thin F.graph J z v U) :
      ∃ s t, Outer.ThinSide F F.start u z H L K s ∧ Outer.ThinSide F z v F.finish H L K t ∧
        s.last = t.first ∧ Outer.Replacement F.graph F.start F.finish H K 2
          (Outer.sideCount u + Outer.sideCount v) (s.join t) := by
    have h₁ : Subpiece F F.start u z := ⟨[],v,hw,.nil _,hu,hv⟩
    have h₂ : Subpiece F z v F.finish :=
      ⟨u,[],hw.trans (List.append_nil _).symm,hu,hv,.nil _⟩
    obtain ⟨s,hs⟩ := Outer.thin_side hf hu (part _ _ _ h₁ hl)
    obtain ⟨t,ht⟩ := Outer.thin_side hf hv (part _ _ _ h₂ hr)
    exact ⟨s,t,hs,ht,hs.replacement.represents.last.trans ht.replacement.represents.first.symm,
      hs.replacement.join ht.replacement⟩
  refine ⟨sides,?_⟩
  rintro ⟨u,v,z,hw,hu,hv,hl,hr⟩
  obtain ⟨s,t,_,_,_,h⟩ := sides u v z hw hu hv hl hr
  exact ⟨_,h.ready,h.represents,h.leaves,
    h.high.trans (Nat.add_le_add (Outer.sideCount_le u) (Outer.sideCount_le v))⟩

end VASS.Ordinary.Raw.Terminal
