import Proofs.Upper.PositionCharge.Kept

/-! Insert the actual stock at each seam. The comparison sequence
uses zero beyond the last starting cut, so padding has zero cost. -/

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
    {f : Arc d → ℤ} {j : I}

def errorAt (u v r : ℕ → ℤ) (t : ℕ) :=
  (u t - r t).natAbs + (v t - r (t+1)).natAbs

theorem compare_jumps (u v r : ℕ → ℤ) (hz : r h = 0) :
    seams u v h ≤ (r 0).natAbs + ∑ t ∈ range h, errorAt u v r t := by
  unfold seams
  calc
    _ ≤ ∑ t ∈ range (h+1),
        (((if t < h then u t else 0) - r t).natAbs +
        ((if t = 0 then 0 else v (t-1)) - r t).natAbs) := by
      refine sum_le_sum fun t _ => ?_
      unfold jump
      rw [← sub_sub_sub_cancel_right _ _ (r t)]
      exact Int.natAbs_sub_le ..
    _ = _ := by
      rw [sum_add_distrib,sum_range_succ,sum_range_succ']
      simp only [lt_self_iff_false,ite_false,hz,sub_zero,Int.natAbs_zero,
        add_zero,Nat.succ_ne_zero,Nat.add_sub_cancel,ite_true,zero_sub,Int.natAbs_neg]
      have he : (∑ t ∈ range h, ((if t < h then u t else 0) - r t).natAbs) =
          ∑ t ∈ range h, (u t - r t).natAbs := by
        refine sum_congr rfl fun t ht => ?_
        rw [if_pos (mem_range.mp ht)]
      rw [he]
      simp only [errorAt,sum_add_distrib]
      omega

def reference (E : Band) (D : Shorten.Slot d I) (w : List (Arc d)) (i : Fin d) (t : ℕ) :=
  if t*E.length ≤ w.length ∧ i ∈ D.guard then E.entry (initial D) w t i else 0

noncomputable def discrepancy (E : Band) (D : Shorten.Slot d I) (w : List (Arc d))
    (Y : ℕ → Place d) (i : Fin d) (t : ℕ) :=
  errorAt (incoming E (initial D) w Y i) (outgoing E (initial D) w Y i)
    (reference E D w i) t

theorem Chain.compare (hc : Chain E D k w M Y) (hn : w.length < h*E.length) (i : Fin d) :
    seams (incoming E (initial D) w Y i) (outgoing E (initial D) w Y i) h ≤
      M + ∑ t ∈ range h, discrepancy E D w Y i t := by
  have hz : reference E D w i h = 0 := if_neg fun he => hn.not_ge he.1
  refine (compare_jumps _ _ _ hz).trans (Nat.add_le_add_right ?_ _)
  unfold reference
  split
  · next hi =>
    have := hc.bounds 0 hi.2
    omega
  simp

theorem margin_bound (he : E.Sized d) (m : ℕ) :
    E.scale * (2 * E.margin m) ≤ 12*E.length + 12*E.edge*(E.scale*m) := by
  unfold Band.margin
  calc
    _ ≤ 12*(E.scale*(E.low + E.edge + 1)) + 12*E.edge*(E.scale*m) := by
      ring_nf
      omega
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 12 he.large) _

end VASS.Ordinary.Travel.Pricing.Tiles
