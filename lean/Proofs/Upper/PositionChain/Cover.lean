import Proofs.Upper.PositionChain.Cuts
import Proofs.Upper.ReturnPrices.Reading

/-! Every full position of a nonempty high return starts above the
band. Count the shorter tail just once, regardless of the horizon. -/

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

theorem Band.reading_sum (E : Band) (w : List (Arc d)) (h : ℕ) (f : Arc d → ℤ) :
    (∑ t ∈ range h, reading f (E.piece w t)) = reading f (E.pre w h) := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih,pre_next,reading_append]

theorem chain (he : E.Sized d) (hg : D.Bounded (k+1) E.edge)
    (hv : D.valid w M) (hh : D.high w H) (ht : E.top ≤ H) :
    ∃ Y, Chain E D k w M Y := by
  have hp : ∀ t, ∃ X : Place d, X.Ready E D.graph D.guard k (E.pc D.base.pc w t)
      (E.entry (initial D) w t) (E.piece w t) (E.pc D.base.pc w (t+1)) := by
    intro t
    rcases (E.short w t).eq_or_lt with hf|hf
    · have hn : w ≠ [] := by
        intro hz
        have := he.pos
        simp [hz,Band.piece] at hf
        omega
      have h : ∃ i ∈ D.guard, (E.top:ℤ) < E.entry (initial D) w t i := by
        by_contra! h
        exact hh hn ⟨_,_,(E.split w t).symm,fun i hi =>
          (h _ hi).trans (Int.ofNat_le.mpr ht)⟩
      obtain ⟨X,hx⟩ := choose_position he hg.length hg.updates hg.counters h
        (E.trace hv.1.trace t) (E.legal hv.1.legal t) hf
      exact ⟨X,.inl ⟨hf,hx⟩⟩
    exact ⟨⟨∅,0⟩,.inr ⟨hf,rfl,rfl⟩⟩
  choose Y hy using hp
  exact ⟨Y,he,hg,hv,hy⟩

theorem Chain.supply (hc : Chain E D k w M Y) (t : ℕ) :
    Supply D.graph (D.guard \ (Y t).free) (E.pc D.base.pc w t)
      (E.entry (initial D) w t) (E.piece w t) (E.pc D.base.pc w (t+1))
      E.low E.block E.requests E.copies (Y t).pool :=
  (hc.ready t).supply (E.trace hc.valid.1.trace _) (E.legal hc.valid.1.legal _)

theorem Chain.lost_at (hc : Chain E D k w M Y) (t : ℕ) :
    E.scale * (Y t).unused (E.piece w t) ≤
      E.scale * missed (E.clear D.guard) (E.entry (initial D) w t) (E.piece w t) +
      2 * (E.piece w t).length + if t = w.length / E.length then E.scale * E.length else 0 := by
  rcases hc.ready t with ⟨hn,h⟩|⟨hn,-⟩
  · exact h.lost.trans (by rw [hn]; omega)
  have h : w.length / E.length < t+1 := by
    rw [Nat.div_lt_iff_lt_mul hc.sized.pos]
    exact lt_of_not_ge fun g => hn.ne ((Band.full hc.sized.pos).mpr g)
  by_cases ht : t = w.length / E.length
  · rw [if_pos ht]
    exact (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hn.le)).trans (Nat.le_add_left ..)
  have h' := (Nat.div_lt_iff_lt_mul hc.sized.pos).mp
    (show w.length / E.length < t by omega)
  simp [Band.empty h'.le,Place.unused]

theorem Chain.lost (hc : Chain E D k w M Y) (hn : w.length < h*E.length) :
    E.scale * unused E h w Y ≤ E.scale * missed (E.clear D.guard) (initial D) w +
      2 * w.length + E.scale * E.length := by
  have ht := (Nat.div_lt_iff_lt_mul hc.sized.pos).mpr hn
  rw [unused,mul_sum]
  refine (sum_le_sum (s := range h) (fun t _ => hc.lost_at t)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_ite_eq',
    if_pos (mem_range.mpr ht),Band.missed_sum,Band.pre_sum,Band.pre_end hn.le]

theorem Chain.covered_sum (hc : Chain E D k w M Y) (hn : w.length ≤ h*E.length) :
    (∑ t ∈ range h, covered (Y t).pool) + unused E h w Y = w.length := by
  rw [unused,← sum_add_distrib]
  refine Eq.trans (b := ∑ t ∈ range h, (E.piece w t).length) (sum_congr rfl ?_) ?_
  · intro t _
    exact Nat.add_sub_of_le (hc.supply t).le
  rw [Band.pre_sum,Band.pre_end hn]

end VASS.Ordinary.Travel.Pricing.Tiles
