import Proofs.Upper.PositionCharge.Compare

/-! Free coordinates pay for uncovered edges. An omitted coordinate
pays its two endpoint estimates, or a single peak on the short tail. -/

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

theorem Chain.full_error (hc : Chain E D k w M Y) (hf : (E.piece w t).length = E.length)
    (i : Fin d) :
    discrepancy E D w Y i t ≤
      2 * E.margin (missed (E.clear D.guard) (E.entry (initial D) w t) (E.piece w t)) +
      E.edge * (Y t).unused (E.piece w t) := by
  have hn := (Band.full hc.sized.pos).mp hf
  have hn' : t * E.length ≤ w.length := by rw [Nat.succ_mul] at hn; omega
  have hs := hc.ready t
  have hv := (hs.resolve_right fun h => h.1.ne hf).2
  simp only [discrepancy,errorAt,incoming,outgoing,Place.incoming,Place.outgoing,reference,
    hn,hn',true_and]
  by_cases hi : i ∈ D.guard
  · rw [if_pos hi,if_pos hi,Band.entry_next,Pi.add_apply]
    by_cases hu : i ∈ (Y t).free
    · rw [if_pos hu,if_pos hu,sub_self,Int.natAbs_zero,zero_add,add_sub_add_left_eq_sub]
      exact (update_cost hv.supply (E.trace hc.valid.1.trace t) hc.graph.updates i).trans
        (Nat.le_add_left ..)
    rw [if_neg hu,if_neg hu]
    have ha := hv.endpoints i (mem_sdiff.mpr ⟨hi,hu⟩)
    have hb := (hc.bounds t hi).1
    have hz := (hc.bounds (t+1) hi).1
    rw [Band.entry_next,Pi.add_apply] at hz
    omega
  simp [hi,show i ∉ (Y t).free from fun h => hi (hv.free h)]

theorem Chain.tail_error (hc : Chain E D k w M Y) (hf : (E.piece w t).length < E.length)
    (i : Fin d) :
    discrepancy E D w Y i t ≤ if t = w.length / E.length then M else 0 := by
  have hn : ¬ (t+1)*E.length ≤ w.length :=
    fun h => hf.ne ((Band.full hc.sized.pos).mpr h)
  have hs := (hc.ready t).resolve_left fun h => hf.ne h.1
  simp only [discrepancy,errorAt,incoming,outgoing,Place.incoming,Place.outgoing,reference,
    hn,false_and,ite_false,hs.2.1,notMem_empty,sub_zero,Int.natAbs_zero,add_zero]
  split
  · next h =>
    have he : t = w.length / E.length :=
      le_antisymm ((Nat.le_div_iff_mul_le hc.sized.pos).mpr h.1)
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hc.sized.pos).mpr (lt_of_not_ge hn)))
    rw [if_pos he]
    have := hc.bounds t h.2
    omega
  simp

theorem Chain.scaled (hc : Chain E D k w M Y) (i : Fin d) (t : ℕ) :
    E.scale * discrepancy E D w Y i t ≤
      12 * (E.piece w t).length +
      12*E.edge*(E.scale * missed (E.clear D.guard) (E.entry (initial D) w t) (E.piece w t)) +
      E.edge*(E.scale * (Y t).unused (E.piece w t)) +
      if t = w.length / E.length then E.scale*M else 0 := by
  rcases (E.short w t).eq_or_lt with hf|hf
  · refine (Nat.mul_le_mul_left _ (hc.full_error hf i)).trans ?_
    rw [hf,Nat.mul_add,Nat.mul_left_comm E.scale E.edge]
    exact (Nat.add_le_add_right (margin_bound hc.sized _) _).trans (Nat.le_add_right ..)
  refine (Nat.mul_le_mul_left _ (hc.tail_error hf i)).trans ?_
  rw [mul_ite,mul_zero]
  exact Nat.le_add_left ..

end VASS.Ordinary.Travel.Pricing.Tiles
