import Proofs.Upper.SupportedMixed.Paths
import Proofs.Upper.Mixed.Names
import Proofs.Upper.Components.Prefix

/-! An old control either has local motion in both directions, or its
sampled readings are confined to an interval of width E. The labels
use the appropriate alternative independently at each control. -/

namespace VASS.Ordinary.Raw.Terminal.Support

open Plane Store Exchange Linear Linear.Ordered
variable {d p q r b t L M N T B Q K n m E : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

def Sample (J : Journey d) (p : ℕ) (ξ : Stocking d) :=
  ∃ u v, J.word = u ++ v ∧ Run J.graph J.start u ⟨p,ξ⟩

def Narrow (J : Journey d) (i : Fin d) (E p : ℕ) :=
  ∀ ξ η, Sample J p ξ → Sample J p η → ξ i ≤ η i + E

def LocalMotion (J : Journey d) (i : Fin d) (E : ℕ) :=
  ∀ p, BothSigns (Slot.inside J.graph p) i ∨ Narrow J i E p

theorem local_moves (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hi : BothSigns (Slot.inside G p) i) :
    ∃ N, Moves G p i N (radius L) := by
  let x : Config d := ⟨p,0⟩
  have hs := Slot.atPoint_slot G x
  obtain ⟨N,h⟩ := Exchange.moves hs.strong (p := p) (.inl rfl) (hs.length_le.trans hl)
    (fun _ ha j => hv _ (hs.sub ha) j) hi
  obtain ⟨u,hu,hu',he⟩ := h.forward
  obtain ⟨v,hv,hv',hf⟩ := h.backward
  exact ⟨N,h.pos,h.size,⟨u,hu.mono hs.sub,hu',he⟩,⟨v,hv.mono hs.sub,hv',hf⟩⟩

abbrev Label (d E D M : ℕ) := Fin (E+1) ⊕ Name d D M

def Labels (J : Journey d) (i : Fin d) (K E D M : ℕ) (y : Config d) :
    Label d E D M → Prop
  | .inl v => Narrow J i E (control K y.pc) ∧ y.stock i % (E+1) = v.val
  | .inr a => Named J.graph i K D M y a

theorem label (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (hi : LocalMotion J i E) (K D : ℕ) (y : Config d) :
    ∃ a, Labels J i K E D (radius L) y a := by
  rcases hi (control K y.pc) with h | h
  · by_cases hy : High J.graph i D y
    · obtain ⟨N,h⟩ := local_moves hl hv h
      exact ⟨.inr (.inr (⟨N,Nat.lt_succ_of_le h.size⟩,
        ⟨_,lt_of_lt_of_le (Nat.mod_lt _ h.pos) h.size⟩)),hy,h,rfl⟩
    unfold High at hy
    push Not at hy
    obtain ⟨j,hj,h,h'⟩ := hy
    exact ⟨.inr (.inl (j,⟨_,h'⟩)),hj,h,rfl⟩
  exact ⟨.inl ⟨_,Nat.mod_lt _ (Nat.succ_pos _)⟩,h,rfl⟩

theorem sample (hx : J.start.stock i ≤ K)
    (he : w.map (project K) = J.word) (h : w = u ++ v)
    (hu : Run (trim J.graph J.start i K) (up i K J.start) u z) :
    Sample J (control K z.pc) z.stock := by
  have ht : Valid (Eliminate.unit i) K (up i K J.start) :=
    value_pack _ (by simpa using hx)
  have hg := (Store.backward (hu.mono trim_sub) ht).2.1
  have hh : forget K (up i K J.start) = J.start :=
    forget_lift (x := J.start) (f := Eliminate.unit i) (by simpa using hx)
  rw [hh] at hg
  exact ⟨_,v.map (project K),by rw [← List.map_append,← h,he],hg⟩

end VASS.Ordinary.Raw.Terminal.Support
