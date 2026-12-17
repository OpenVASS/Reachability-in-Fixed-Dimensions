import Statements.OrderedRecords
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Boundary relations. A variable not on the boundary of two consecutive
subproblems can be kept on the one side on which it occurs. -/

namespace VASS.Linear.Records

open Finset
open scoped Classical

variable {V : Type} {l w a n d r t u k c b : ℕ} {X : Records V l}
    {P Q : Finset V} {s z y g : Finset ℕ} {f : ℕ → V → Fin (l+1)} {m : ℕ → ℝ}

def rel (X : Records V l) (P : Finset V) (s : Finset ℕ) :
    Set ((P → Fin (l+1)) × (P → Fin (l+1))) :=
  {p | ∃ f : ℕ → V → Fin (l+1), Antitone f ∧
    (∀ t ∈ s, X.accept t (f (2*t)) (f (2*t+1))) ∧
    ∀ t (i : P), p.2 i ≤ f t i ∧ f t i ≤ p.1 i}

theorem rel_mono (X : Records V l) (P : Finset V) (h : z ⊆ s) :
    X.rel P s ⊆ X.rel P z := by
  rintro p ⟨f,hf,hs,hb⟩
  exact ⟨f,hf,fun t ht => hs t (h ht),hb⟩

theorem project (hp : P ⊆ Q) (h : X.rel Q s ⊆ X.rel Q z) : X.rel P s ⊆ X.rel P z := by
  rintro ⟨u,v⟩ ⟨f,hf,hs,hb⟩
  let u' : Q → Fin (l+1) := fun i => if hi : i.val ∈ P then u ⟨i.val,hi⟩ else ⊤
  let v' : Q → Fin (l+1) := fun i => if hi : i.val ∈ P then v ⟨i.val,hi⟩ else ⊥
  have h' : (u',v') ∈ X.rel Q s := by
    refine ⟨f,hf,hs,?_⟩
    intro t i
    by_cases hi : i.val ∈ P
    · simpa only [u',v',dif_pos hi] using hb t ⟨i.val,hi⟩
    · simp [u',v',hi]
  obtain ⟨g,hg,hz,hb'⟩ := h h'
  refine ⟨g,hg,hz,fun t i => ?_⟩
  simpa only [u',v',dif_pos i.property] using hb' t ⟨i.val,hp i.property⟩

theorem project_eq (hp : P ⊆ Q) (h : X.rel Q s = X.rel Q z) :
    X.rel P s = X.rel P z :=
  Set.Subset.antisymm (project hp h.le) (project hp h.ge)

structure Separated (X : Records V l) (P : Finset V) (s z : Finset ℕ) : Prop where
  earlier : ∀ t ∈ s, ∀ u ∈ z, t < u
  shared : ∀ t ∈ s, ∀ u ∈ z, ∀ i ∈ X.active t, i ∈ X.active u → i ∈ P

theorem Separated.sub (h : X.Separated P s z) (hy : y ⊆ s) (hg : g ⊆ z) :
    X.Separated P y g :=
  ⟨fun t ht u hu => h.earlier t (hy ht) u (hg hu),
   fun t ht u hu => h.shared t (hy ht) u (hg hu)⟩

theorem Separated.cut (h : X.Separated P s z) :
    ∃ k, (∀ t ∈ s, 2*t+1 < k) ∧ (∀ u ∈ z, k ≤ 2*u) := by
  refine ⟨s.sup (fun t => 2*t+2),fun t ht => ?_,fun u hu => ?_⟩
  · exact le_sup (f := fun t => 2*t+2) ht
  · exact Finset.sup_le fun t ht => by have := h.earlier t ht u hu; omega

theorem Separated.compose (h : X.Separated P s z) {p : (P → Fin (l+1)) × (P → Fin (l+1))} :
    p ∈ X.rel P (s ∪ z) ↔ ∃ w, (p.1,w) ∈ X.rel P s ∧ (w,p.2) ∈ X.rel P z := by
  obtain ⟨k,hs,hz⟩ := h.cut
  constructor
  · rintro ⟨f,hf,hg,hb⟩
    refine ⟨fun i => f k i,⟨f ∘ (fun t => min t k),
      hf.comp_monotone (fun _ _ h => min_le_min_right _ h),?_,?_⟩,
      ⟨f ∘ (fun t => max t k),hf.comp_monotone (fun _ _ h => max_le_max_right _ h),?_,?_⟩⟩
    · intro t ht
      have := hs t ht
      simpa only [Function.comp_apply,min_eq_left (show 2*t ≤ k by omega),
        min_eq_left this.le] using hg t (mem_union_left _ ht)
    · exact fun t i => ⟨hf (min_le_right _ _) _,(hb _ i).2⟩
    · intro t ht
      have := hz t ht
      simpa only [Function.comp_apply,max_eq_left this,
        max_eq_left (show k ≤ 2*t+1 by omega)] using hg t (mem_union_right _ ht)
    · exact fun t i => ⟨(hb _ i).1,hf (le_max_right _ _) _⟩
  · rintro ⟨w,⟨f,hf,h₁,hb⟩,g,hg,h₂,hc⟩
    let left := fun i => ∃ t ∈ s, i ∈ X.active t
    let F := fun t i => if i ∈ P then if t < k then f t i else g t i
      else if left i then f t i else g t i
    refine ⟨F,?_,?_,?_⟩
    · intro t u htu i
      by_cases hi : i ∈ P
      · simp only [F,if_pos hi]
        split <;> split
        · exact hf htu i
        · omega
        · exact (hc u ⟨i,hi⟩).2.trans (hb t ⟨i,hi⟩).1
        · exact hg htu i
      · simp only [F,if_neg hi]
        split
        · exact hf htu i
        · exact hg htu i
    · intro t ht
      rcases mem_union.mp ht with ht|ht
      · have e : ∀ r < k, ∀ i ∈ X.active t, f r i = F r i := by
          intro r hr i hi
          have hli : left i := ⟨t,ht,hi⟩
          simp [F,hr,hli]
        have := hs t ht
        exact X.localize (h₁ t ht) (e _ (by omega)) (e _ this)
      · have e : ∀ r, k ≤ r → ∀ i ∈ X.active t, g r i = F r i := by
          intro r hr i hi
          by_cases hp : i ∈ P
          · simp [F,hp,hr.not_gt]
          · have hl : ¬ left i := by
              rintro ⟨u,hu,hui⟩
              exact hp (h.shared u hu t ht i hui hi)
            simp [F,hl,hp]
        have := hz t ht
        exact X.localize (h₂ t ht) (e _ this) (e _ (by omega))
    · intro t i
      simp only [F,if_pos i.property]
      split
      · exact ⟨(hc t i).1.trans ((hc t i).2.trans (hb t i).1),(hb t i).2⟩
      · exact ⟨(hc t i).1,(hc t i).2.trans ((hb t i).1.trans (hb t i).2)⟩

theorem Separated.replace (h : X.Separated P s z) (h' : X.Separated P y g)
    (e : X.rel P y = X.rel P s) (e' : X.rel P g = X.rel P z) :
    X.rel P (y ∪ g) = X.rel P (s ∪ z) := by
  ext p
  rw [h.compose,h'.compose,e,e']

end VASS.Linear.Records
