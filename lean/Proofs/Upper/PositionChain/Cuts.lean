import Statements.PositionChain
import Proofs.Upper.BandPosition.Edit

/-! Controls and readings at the cuts of an actual word. The sums
include all positions, even those with no offers. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Shorten
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop}
    {P N : ℕ}
    {E : Band} {X : Place d}
    {δ : Row d}
    {I : Type} {D : Shorten.Slot d I} {Y : ℕ → Place d}
    {jobs : ℕ → List (Action d)} {debt : ℕ → Row d}

@[simp] theorem Band.pre_zero (E : Band) (w : List (Arc d)) : E.pre w 0 = [] := by
  simp [pre]

theorem Band.pre_end (hn : w.length ≤ t*E.length) : E.pre w t = w :=
  List.take_of_length_le hn

theorem Band.split (E : Band) (w : List (Arc d)) (t : ℕ) :
    E.pre w t ++ w.drop (t*E.length) = w := List.take_append_drop _ _

theorem Band.pre_next (E : Band) (w : List (Arc d)) (t : ℕ) :
    E.pre w (t+1) = E.pre w t ++ E.piece w t := by
  rw [pre,Nat.succ_mul,List.take_add]
  rfl

theorem Band.piece_drop (E : Band) (w : List (Arc d)) (t : ℕ) :
    E.piece w t ++ w.drop ((t+1)*E.length) = w.drop (t*E.length) := by
  rw [piece,Nat.succ_mul,← List.drop_drop,List.take_append_drop]

@[simp] theorem Band.entry_zero (E : Band) (x : Row d) (w : List (Arc d)) :
    E.entry x w 0 = x := by simp [entry,zero_effect]

theorem Band.entry_next (E : Band) (x : Row d) (w : List (Arc d)) (t : ℕ) :
    E.entry x w (t+1) = E.entry x w t + effect (E.piece w t) := by
  rw [entry,pre_next,pair_effect,← add_assoc]
  rfl

theorem Band.full (he : 0 < E.length) :
    (E.piece w t).length = E.length ↔ (t+1)*E.length ≤ w.length := by
  rw [piece,List.length_take,List.length_drop,Nat.succ_mul]
  omega

theorem Band.short (E : Band) (w : List (Arc d)) (t : ℕ) :
    (E.piece w t).length ≤ E.length := List.length_take_le ..

theorem Band.empty (hn : w.length ≤ t*E.length) : E.piece w t = [] := by
  rw [piece,List.drop_eq_nil_of_le hn,List.take_nil]

theorem start_eq (hw : Walk G p w q) : startPC q w = p := by
  cases hw <;> rfl

theorem Band.pc_zero (hw : Walk G p w q) (E : Band) : E.pc q w 0 = p := by
  simpa [pc] using start_eq hw

theorem Band.pc_end (hn : w.length ≤ t*E.length) (q : ℕ) : E.pc q w t = q := by
  rw [pc,List.drop_eq_nil_of_le hn,startPC]

theorem Band.trace (hw : Walk G p w q) (E : Band) (t : ℕ) :
    Walk G (E.pc q w t) (E.piece w t) (E.pc q w (t+1)) := by
  have h : Walk G p (E.pre w t ++ w.drop (t*E.length)) q := by rwa [split]
  obtain ⟨r,-,hr⟩ := h.cut
  have hr' : E.pc q w t = r := start_eq hr
  rw [← E.piece_drop w t] at hr
  obtain ⟨s,hs,hs'⟩ := hr.cut
  have he : E.pc q w (t+1) = s := start_eq hs'
  rwa [hr',he]

theorem Band.cut (E : Band) (he : E.piece w t = u ++ v) :
    w = (E.pre w t ++ u) ++ (v ++ w.drop ((t+1)*E.length)) := by
  rw [List.append_assoc,← List.append_assoc u,← he,piece_drop,split]

theorem Band.legal (hl : Legal S x w) (E : Band) (t : ℕ) :
    Legal S (E.entry x w t) (E.piece w t) := by
  intro u v he i hi
  simpa only [entry,Pi.add_apply,add_assoc,effect_append] using
    hl _ _ (E.cut he) i hi

theorem Band.below (hb : Below S x w M) (E : Band) (t : ℕ) :
    Below S (E.entry x w t) (E.piece w t) M := by
  intro u v he i hi
  simpa only [entry,Pi.add_apply,add_assoc,effect_append] using
    hb _ _ (E.cut he) i hi

theorem Band.pre_sum (E : Band) (w : List (Arc d)) (h : ℕ) :
    (∑ t ∈ range h, (E.piece w t).length) = (E.pre w h).length := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih,pre_next,List.length_append]

theorem Band.missed_sum (E : Band) (w : List (Arc d)) (h : ℕ) (x : Row d)
    (good : Row d → Prop) :
    (∑ t ∈ range h, missed good (E.entry x w t) (E.piece w t)) =
      missed good x (E.pre w h) := by
  induction h with
  | zero => simp [missed]
  | succ h ih =>
    rw [sum_range_succ,ih,pre_next,missed_append]
    rfl

end VASS.Ordinary.Travel.Pricing.Tiles
