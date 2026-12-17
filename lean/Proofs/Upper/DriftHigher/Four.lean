import Statements.DriftHigher
import Proofs.Upper.SupportPrice.Drift
import Proofs.Upper.MixedProjection.Locate
import Proofs.Upper.RankDefect.Loss

/-! With predecessor four and a nonempty store, the remaining
parameters are forced. In the presence of cancellation a small
support requires a different component with a large one-way drift. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}
variable {e : ℕ}

theorem DriftCase.four (hc : DriftCase G H A n 4 a e) (hg : cycleSpace G ≤ H)
    (hw : Responsive J H) (ho : GoodOrigin G H J A n L 4 B)
    (hs : HardPiece G H J A n L 4 s h U) (hn : A.after.Nonempty) :
    dimension H = 9 ∧ rankOn H A.waiting = 6 ∧ rankOn H A.after = 1 ∧
    rankOn (silentSpace H A.after) A.waiting = 5 ∧
    (∀ K, Reads G A K → K.length ≤ n + elementary a n →
      ∀ i ∈ A.after, Drift A i (elementary e n)) ∧
    (Cancels A.word A.after → ¬ReachControl A.word A.finish.pc A.start.pc) ∧
    (n < G.length → d = 10 ∧ WidePair A (elementary e n)) := by
  obtain ⟨i,hi⟩ := hn
  have h₁ := hw.rank (hs.waiting (hs.good.progress.1 hi)) hi
  have h₂ := hs.residual hg
  have h₃ := hs.projected hg
  have h₄ := rankOn_silent H hs.good.progress.1
  have h₅ : dimension H ≤ 9 := by cases ho.origin <;> omega
  obtain ⟨P,hp,_,hP⟩ := ho.letters (by omega)
  have hv : BoundUpdates G n := fun _ h j => (hP.1 _ h j).trans hp
  refine ⟨by omega,by omega,by omega,by omega,hc.drift hv (by omega) (by omega),
    hc.separate (by omega) (by omega) (by omega),?_⟩
  intro hl
  constructor
  · cases ho.origin <;> omega
  cases hc.wide with
  | wide _ _ h => exact h
  | _ => omega

theorem split_motion (hv : BoundUpdates A.word n) (hc : CancelsAt A q)
    (hd : ∀ i ∈ A.after, Drift A i E) :
    ∃ i ∈ A.after, ∃ p, ¬SameComponent A.word p q ∧ OneWay A.word p i ∧
      ∃ ξ η, Seen A.word A p ξ ∧ Seen A.word A p η ∧ ξ i + E < η i := by
  obtain ⟨u,v,hu,hv',hr,hn⟩ := hc
  have h₀ : Cancels (Slot.inside A.word q) A.after :=
    ⟨q,u,v,Slot.inside_walk hu (.self _ _) (.self _ _),
      Slot.inside_walk hv' (.self _ _) (.self _ _),hr,hn⟩
  obtain ⟨i,hi,hb⟩ := h₀.both
  obtain ⟨p,hp,he⟩ := hd i hi
  refine ⟨i,hi,p,?_,hp,he⟩
  intro h
  have hsub : Slot.inside A.word q ⊆ Slot.inside A.word p := by
    intro a ha
    obtain ⟨hm,hx,hy⟩ := Slot.inside_mem.mp ha
    exact Slot.inside_mem.mpr ⟨hm,h.trans hx,h.trans hy⟩
  have hm : ∀ w, SimpleCycle (Slot.inside A.word q) w →
      SimpleCycle (Slot.inside A.word p) w := by
    rintro w ⟨⟨r,hw⟩,he⟩
    exact ⟨⟨r,hw.mono hsub⟩,he⟩
  obtain ⟨⟨w,hw,hw'⟩,⟨t,ht,ht'⟩⟩ := hb
  have hb' : BothSigns (Slot.inside A.word p) i :=
    ⟨⟨_,hm w hw,hw'⟩,⟨_,hm t ht,ht'⟩⟩
  obtain ⟨N,hN⟩ := Support.local_moves (Nat.le_add_right _ n)
    (fun _ h j => (hv _ h j).trans (Nat.le_add_left ..)) hb'
  have := hN.pos
  rcases hp with hp|hp
  · obtain ⟨w,h,_,he⟩ := hN.backward
    have := hp w h
    omega
  obtain ⟨w,h,_,he⟩ := hN.forward
  have := hp w h
  omega

end VASS.Ordinary.Raw.Terminal.Outer
