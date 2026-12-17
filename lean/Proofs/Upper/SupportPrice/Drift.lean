import Statements.OneWay
import Proofs.Upper.SupportedMixed.Names
import Proofs.Upper.SlotRule.Sign

/-! The mixed-store hypothesis on the deduplicated word holds unless
a pair of actual readings is far apart at a one-way control. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

noncomputable def supportVisit (A : Chunk d) : Journey d := by
  classical
  exact ⟨A.word.dedup,A.word,A.start,A.finish⟩

theorem support_below (A : Chunk d) : (supportVisit A).graph ⊆ A.word := by
  classical
  exact fun _ h => List.mem_dedup.mp h

theorem support_above (A : Chunk d) : A.word ⊆ (supportVisit A).graph := by
  classical
  exact fun _ h => List.mem_dedup.mpr h

theorem support_short (h : A.word ⊆ G) : (supportVisit A).graph.length ≤ G.length := by
  classical
  exact clamp_length (List.nodup_dedup _) ((support_below A).trans h)

theorem one_way (h : ¬BothSigns (Slot.inside (supportVisit A).graph p) i) :
    OneWay A.word p i := by
  obtain ⟨a,ha,hc⟩ := sign_choice h
  have ht (w) (hw : Walk A.word p w p) : 0 ≤ Ordinary.cost a w :=
    hc.closed (Slot.inside_walk (hw.mono (support_above A)) (.self _ _) (.self _ _))
  rcases ha with rfl|rfl
  · left
    intro w hw
    simpa [Ordinary.cost] using ht w hw
  right
  intro w hw
  have he : Ordinary.cost (-Eliminate.unit i) w = -effect w i := by
    simp [Ordinary.cost,pairing,Eliminate.unit,ite_mul]
  have h := ht w hw
  rwa [he,neg_nonneg] at h

theorem support_sample (hs : Support.Sample (supportVisit A) p ξ) :
    Seen A.word A p ξ := by
  obtain ⟨u,v,he,hw⟩ := hs
  exact ⟨u,v,he,hw.mono (support_below A)⟩

theorem support_motion (hs : ¬Drift A i E) : Support.LocalMotion (supportVisit A) i E := by
  intro p
  by_cases h : BothSigns (Slot.inside (supportVisit A).graph p) i
  · exact .inl h
  right
  intro ξ η hx hy
  exact le_of_not_gt fun he => hs ⟨p,one_way h,η,ξ,support_sample hy,support_sample hx,he⟩

end VASS.Ordinary.Raw.Terminal.Outer
