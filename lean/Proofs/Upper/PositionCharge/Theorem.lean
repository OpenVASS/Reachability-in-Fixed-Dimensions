import Proofs.Upper.PositionCharge.Local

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

theorem Chain.seam_bound (hc : Chain E D k w M Y) (hn : w.length < h*E.length) (i : Fin d) :
    E.scale * seams (incoming E (initial D) w Y i) (outgoing E (initial D) w Y i) h ≤
      toll E M w.length (missed (E.clear D.guard) (initial D) w) (unused E h w Y) := by
  have ht := (Nat.div_lt_iff_lt_mul hc.sized.pos).mpr hn
  refine (Nat.mul_le_mul_left E.scale (hc.compare hn i)).trans ?_
  rw [mul_add,mul_sum]
  refine (Nat.add_le_add_left (sum_le_sum (s := range h)
    (fun t _ => hc.scaled i t)) (E.scale*M)).trans ?_
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr ht),sum_add_distrib,sum_add_distrib]
  simp only [← mul_sum,Band.pre_sum,Band.missed_sum,Band.pre_end hn.le,unused,toll]
  exact le_of_eq (by ring)

theorem position_charge : PositionCharge := by
  intro d I E D k w M h Y hc hn
  exact ⟨hc.seam_bound hn,hc.cap,hc.readings hn.le⟩

end VASS.Ordinary.Travel.Pricing.Tiles
