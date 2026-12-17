import Statements.SharedPeaks
import Proofs.Upper.SelectionWord.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

theorem Raised.lower (h : Raised G W p α T u i) (he : S ≤ T) :
    Raised G W p α S u i := by
  induction h with
  | peak h => exact .peak (h.mono he)
  | edge _ ih => exact .edge ih
  | circuit hu hv hl hn _ h ih =>
    exact .circuit hu hv hl hn ih (h.imp_right fun h' => h'.mono he)

theorem Raised.append (h : Raised G W p α T u i) (v : List (Arc d)) :
    Raised G W p α T (u++v) i := by
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v a ih =>
    rw [← List.append_assoc]
    exact .edge ih

namespace Share

noncomputable def pending (W : Finset (Fin d)) (α : Row d) (w : List (Arc d)) (T : ℕ) := by
  classical
  exact W.filter fun i => ¬Reaches α w i T

theorem mem : i ∈ pending W α w T ↔ i ∈ W ∧ ¬Reaches α w i T := by
  classical
  simp only [pending, Finset.mem_filter]

theorem shrinks (v : List (Arc d)) : pending W α (w++v) T ⊆ pending W α w T :=
  fun _ h => mem.mpr ⟨(mem.mp h).1,fun e => (mem.mp h).2 (e.early v)⟩

/-- Comparison prefix w ending at the control of the old prefix u. -/
structure Follows (W : Finset (Fin d)) (α : Row d) (D T : ℕ)
    (u w : List (Arc d)) : Prop where
  residue : ∀ i, (D : ℤ) ∣ effect w i - effect u i
  safe : ∀ a b, w = a ++ b → ∀ i ∈ pending W α a T, 0 ≤ α i + effect a i
  same : ∀ i ∈ pending W α w T, effect w i = effect u i
  missed : ∀ i ∈ pending W α w T, ¬Reaches α u i T

theorem Follows.refl (hl : Legal W α u) : Follows W α D T u u :=
  ⟨by simp,fun a b e i hi => hl a b e i (mem.mp hi).1,fun _ _ => rfl,fun _ h => (mem.mp h).2⟩

theorem Follows.after (h : Follows W α D T u w) (hi : i ∈ pending W α (w++g) T) :
    ¬Reaches (α + effect u) g i T := by
  rintro ⟨a,b,e,ha⟩
  apply (mem.mp hi).2
  apply Reaches.join
  exact ⟨a,b,e,by rw [Pi.add_apply,h.same _ (shrinks g hi)]; exact ha⟩

theorem Follows.extend (h : Follows W α D T u w)
    (hd : ∀ i, (D : ℤ) ∣ effect g i - effect f i)
    (hl : Legal (pending W α w T) (α + effect u) g)
    (hn : ∀ i ∈ pending W α w T, ¬Reaches (α + effect u) g i T →
      effect g i = effect f i ∧ ¬Reaches (α + effect u) f i T) :
    Follows W α D T (u++f) (w++g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [effect_append,effect_append,add_sub_add_comm]
    exact dvd_add (h.residue i) (hd i)
  · intro a b he i hi
    rcases List.append_eq_append_iff.mp he with ⟨c,rfl,hc⟩|⟨c,hc,_⟩
    · rw [effect_append,h.same _ (shrinks c hi),← add_assoc]
      exact hl c b hc i (shrinks c hi)
    exact h.safe a c hc i hi
  · intro i hi
    rw [effect_append,effect_append,h.same _ (shrinks g hi),
      (hn _ (shrinks g hi) (h.after hi)).1]
  · intro i hi hit
    exact (hn _ (shrinks g hi) (h.after hi)).2 (hit.later (h.missed _ (shrinks g hi)))

theorem Follows.trail (h : Follows W α D T u w) (hl : Legal W α (u++v)) :
    Follows W α D T (u++v) (w++v) :=
  h.extend (by simp) (fun _ _ e _ hi => (legal_cut hl).2 _ _ e _ (mem.mp hi).1)
    (fun _ _ hn => ⟨rfl,hn⟩)

end Share
end VASS.Ordinary.Raw.Terminal
