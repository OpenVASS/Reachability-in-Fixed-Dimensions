import Proofs.Upper.BandPosition.Ends

/-! Choose the free sites at the start. Even if all cuts fail the
band test, the height assumption gives a strict drop in guard count. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop}
    {P N D : ℕ}
    {E : Band} {X : Place d}

def Band.openSites (E : Band) (S : Finset (Fin d)) (x : Row d) :=
  S.filter fun i => (5 * E.budget : ℕ) ≤ x i

theorem missing (hi : i ∈ S \ E.openSites S x) : x i < (5 * E.budget : ℕ) := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hi,h⟩)

theorem projected_small (hu : w ⊆ G) (hv : BoundUpdates G E.edge)
    (hn : w.length ≤ E.length) (hg : E.clear S (x + effect w)) :
    small (S \ E.openSites S x) E.low (x + effect w) := by
  intro i hi
  apply (hg i (mem_sdiff.mp hi).1).resolve_right
  have := missing hi
  have := within_budget hu hv hn i
  rw [Pi.add_apply,Band.top]
  omega

theorem ends (hu : w ⊆ G) (hv : BoundUpdates G E.edge) (hn : w.length = E.length)
    (hi : i ∈ S \ E.openSites S x) :
    x i ≤ E.margin (missed (E.clear S) x w) ∧
    x i + effect w i ≤ E.margin (missed (E.clear S) x w) := by
  have hg : ∀ u a v, w = u ++ a::v → E.clear S (x + effect u) →
      (x + effect u) i ≤ (E.low:ℤ) := by
    rintro u a v rfl h
    exact projected_small (List.append_subset.mp hu).1 hv
      (by rw [List.length_append] at hn; omega) h i hi
  unfold Band.margin
  rw [Nat.mul_assoc]
  rcases near_ends hu hv hg with he|⟨he,hf⟩
  · have := missing hi
    have := within_budget hu hv hn.le i
    rw [he,hn,Nat.mul_succ,Nat.mul_comm E.edge E.length,← Band.budget]
    omega
  rw [Nat.mul_succ] at hf ⊢
  omega

theorem choose_position (he : E.Sized d) (hl : G.length ≤ E.edge)
    (hv : BoundUpdates G E.edge) (hk : S.card ≤ k+1)
    (hh : ∃ i ∈ S, (E.top:ℤ) < x i) (hw : Walk G p w q)
    (hg : Legal S x w) (hn : w.length = E.length) :
    ∃ X : Place d, X.Valid E G S k p x w q := by
  let T := S \ E.openSites S x
  have ht : T ⊆ S := sdiff_subset
  have hr : T.card ≤ k := by
    obtain ⟨i,hi,hx⟩ := hh
    have h : T ⊂ S := by
      refine ⟨ht,fun hs => ?_⟩
      have := missing (hs hi)
      unfold Band.top at hx
      omega
    have := card_lt_card h
    omega
  have hg' : Legal T x w := fun u v e i hi => hg u v e i (ht hi)
  obtain ⟨s,hs,-,hc⟩ := supply hl hw hg' (n := E.blocks) (b := E.block)
    hn.le E.low E.requests E.copies
  refine ⟨⟨E.openSites S x,s⟩,filter_subset _ _,hr,
    fun i hi => (mem_filter.mp hi).2,hs,?_,fun i hi => ends hw.subset hv hn hi⟩
  have hm : missed (small T E.low) x w ≤ missed (E.clear S) x w := by
    apply missed_mono
    rintro u a v he' h
    have hu := hw.subset
    rw [he'] at hu hn
    exact projected_small (List.append_subset.mp hu).1 hv
      (by rw [List.length_append] at hn; omega) h
  change E.scale * (w.length - covered s) ≤ _
  refine (Nat.mul_le_mul_left _ (show w.length - covered s ≤ missed (E.clear S) x w +
    loss d E.edge E.low E.block E.blocks E.requests E.copies by omega)).trans ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add_left he.discards _

theorem band_position : BandPosition := by
  intro d E G S k p x w q
  exact choose_position

end VASS.Ordinary.Travel.Pricing.Tiles
