import Proofs.Upper.BandPosition.Theorem
import Statements.PositionEdit

/-! Translation supplies the nonfree sites. On the free sites we can
bound every prefix directly by the length of the position, including
the case where many replacements occur near its beginning. -/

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
    {δ : Row d}

theorem Place.Ready.size (h : X.Ready E G S k p x w q) : w.length ≤ E.length :=
  h.elim (fun he => he.1.le) (fun he => he.1.le)

theorem Place.Ready.subset (h : X.Ready E G S k p x w q) : X.free ⊆ S := by
  rcases h with ⟨-,h⟩|⟨-,h,-⟩
  · exact h.free
  simp [h]

theorem Place.Ready.high (h : X.Ready E G S k p x w q) (hi : i ∈ X.free) :
    (5 * E.budget : ℕ) ≤ x i := by
  rcases h with ⟨-,h⟩|⟨-,h,-⟩
  · exact h.high _ hi
  simp [h] at hi

theorem Place.Ready.rank (h : X.Ready E G S k p x w q) (he : e ∈ X.pool) :
    (S \ X.free).card ≤ k := by
  rcases h with ⟨-,h⟩|⟨-,-,h⟩
  · exact h.rank
  simp [h] at he

theorem Place.Ready.supply (h : X.Ready E G S k p x w q) (hw : Walk G p w q)
    (hl : Legal S x w) :
    Supply G (S \ X.free) p x w q E.low E.block E.requests E.copies X.pool := by
  rcases h with ⟨-,h⟩|⟨-,ht,h⟩
  · exact h.supply
  rw [ht,h,sdiff_empty]
  simpa only [frequent,Multiset.filter_zero] using
    retained (m := E.low) (b := E.block) (.skip hw hl) (by simp) E.requests E.copies

theorem low_peak (hb : Below S x w M) (hv : BoundUpdates G E.edge)
    (hy : y ⊆ G) (hn : y.length ≤ E.length) (hd : ∀ i ∈ S, (δ i).natAbs ≤ E.budget) :
    Below S (x-δ) y (M + 2*E.budget) := by
  rintro u v rfl i hi
  have h := within_budget (List.append_subset.mp hy).1 hv
    (by rw [List.length_append] at hn; omega) i
  have hx := hb [] w rfl i hi
  rw [effect_nil] at hx
  have := hd i hi
  rw [Pi.sub_apply]
  omega

theorem Place.Ready.edit (hr : X.Ready E G S k p x w q)
    (hv : BoundUpdates G E.edge) (hw : Walk G p w q) (hl : Legal S x w)
    (hb : Below S x w M) (ha : X.Allows E G S as) (hd : X.Safe E S δ) :
    ∃ y, Walk G p y q ∧ Legal S (x-δ) y ∧ Below S (x-δ) y (M + 2*E.budget) ∧
      (∀ i ∈ S \ X.free, effect y i = effect w i) ∧ (y ++ as.flatMap Action.erased).Perm w := by
  obtain ⟨y,hy,hy',he,hp⟩ := (hr.supply hw hl).use as ha.1 ha.2
  have hn : y.length ≤ E.length := by
    have h := hp.length_eq
    rw [List.length_append] at h
    have := hr.size
    omega
  have h₁ : Legal (S \ X.free) (x-δ) y :=
    hy'.increase fun i hi => by
      rw [Pi.sub_apply]
      have := hd.2 i hi
      omega
  have h₂ : Legal X.free (x-δ) y := by
    apply Legal.by_length hy.subset hv
    intro i hi
    have hf := hr.high hi
    have hδ := hd.1 _ (hr.subset hi)
    have h : y.length * E.edge ≤ E.budget := Nat.mul_le_mul_right _ hn
    rw [Pi.sub_apply,Nat.mul_comm]
    omega
  refine ⟨y,hy,?_,low_peak hb hv hy.subset hn hd.1,he,hp⟩
  intro u v h i hi
  by_cases hf : i ∈ X.free
  · exact h₂ u v h i hf
  exact h₁ u v h i (mem_sdiff.mpr ⟨hi,hf⟩)

theorem position_edit : PositionEdit := by
  intro d E G S k p x w q M X as δ hv hw hl hb hr ha hd
  exact hr.edit hv hw hl hb ha hd

end VASS.Ordinary.Travel.Pricing.Tiles
