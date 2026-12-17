import Statements.PositionCharge
import Proofs.Upper.PositionChain.Theorem
import Proofs.Upper.WeakBlocks.Split
import Proofs.Upper.Rounding.Batch

/-! The retained multiset accounts for the full update and every
observation up to a cost proportional to the uncovered edge count. -/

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

theorem Place.kept_length (X : Place d) : X.kept.length = covered X.pool := by
  simp [kept,covered]

theorem leftover (hs : Supply G S p x w q m b P R X.pool) :
    ∃ v, (X.kept ++ v).Perm w ∧ v.length = X.unused w := by
  obtain ⟨s,he⟩ := Multiset.le_iff_exists_add.mp hs.part
  have hp : (X.kept ++ s.toList).Perm w := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add,he]
    simp [Place.kept]
  have hn := hp.length_eq
  rw [List.length_append,Place.kept_length] at hn
  exact ⟨_,hp,by unfold Place.unused; omega⟩

theorem kept_budget (hs : Supply G S p x w q m b P R X.pool) (hw : Walk G p w q)
    (hv : BoundUpdates G E.edge) (hn : w.length ≤ E.length) (i : Fin d) :
    (effect X.kept i).natAbs ≤ E.budget := by
  obtain ⟨v,hp,-⟩ := leftover hs
  have hu : X.kept ++ v ⊆ G := hp.subset.trans hw.subset
  exact within_budget (List.append_subset.mp hu).1 hv
    (by rw [Place.kept_length]; exact hs.le.trans hn) _

theorem update_cost (hs : Supply G S p x w q m b P R X.pool) (hw : Walk G p w q)
    (hv : BoundUpdates G L) (i : Fin d) :
    (effect X.kept i - effect w i).natAbs ≤ L * X.unused w := by
  obtain ⟨v,hp,hv'⟩ := leftover hs
  have hu : X.kept ++ v ⊆ G := hp.subset.trans hw.subset
  have h := effect_bound (List.append_subset.mp hu).2 i L (fun a ha => hv a ha i)
  rw [← effect_perm hp,effect_append,← hv',Nat.mul_comm L]
  omega

theorem reading_cost (hs : Supply G S p x w q m b P R X.pool) (hw : Walk G p w q)
    {A : I → Arc d → ℤ} (ha : Limited G A L) (j : I) :
    (reading (A j) w - reading (A j) X.kept).natAbs ≤ L * X.unused w := by
  obtain ⟨v,hp,hv'⟩ := leftover hs
  have hu : X.kept ++ v ⊆ G := hp.subset.trans hw.subset
  rw [← reading_perm _ hp,reading_append,add_sub_cancel_left,← hv',Nat.mul_comm L]
  exact reading_bound (List.append_subset.mp hu).2 ha j

theorem Chain.readings (hc : Chain E D k w M Y) (hn : w.length ≤ h*E.length) (j : I) :
    (reading (D.row j) w - ∑ t ∈ range h, reading (D.row j) (Y t).kept).natAbs ≤
      E.edge * unused E h w Y := by
  have hs := E.reading_sum w h (D.row j)
  rw [Band.pre_end hn] at hs
  rw [← hs,← sum_sub_distrib,unused,mul_sum]
  exact Rounding.weighted_bound _ _ (fun t =>
    reading_cost (hc.supply t) (E.trace hc.valid.1.trace t) hc.graph.rows j) _

theorem Chain.bounds (hc : Chain E D k w M Y) (t : ℕ) (hi : i ∈ D.guard) :
    0 ≤ E.entry (initial D) w t i ∧ E.entry (initial D) w t i ≤ (M:ℤ) :=
  ⟨hc.valid.1.legal _ _ (E.split w t).symm i hi,hc.valid.2 _ _ (E.split w t).symm i hi⟩

theorem Chain.cap (hc : Chain E D k w M Y) (t : ℕ) (i : Fin d) :
    incoming E (initial D) w Y i t ≤ (M:ℤ) ∧
    outgoing E (initial D) w Y i t ≤ (M + E.budget : ℕ) := by
  simp only [incoming,outgoing,Place.incoming,Place.outgoing]
  split
  · next hi =>
    have hx := (hc.bounds t ((hc.ready t).subset hi)).2
    have := kept_budget (hc.supply t) (E.trace hc.valid.1.trace _) hc.graph.updates
      (E.short w _) i
    omega
  omega

end VASS.Ordinary.Travel.Pricing.Tiles
