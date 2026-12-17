import Proofs.Upper.OrderedRecords.Relations

/-! Layer the records by the maximum number of disjoint steps in a
chain ending there. Each layer of positive width has a common variable,
and any unassigned variable occurs in at most two adjacent layers. -/

namespace VASS.Linear.Records

open Finset
open scoped Classical

variable {V : Type} {l w a n d r t u k c b : ℕ} {X : Records V l}
    {P Q : Finset V} {s z y g : Finset ℕ} {f : ℕ → V → Fin (l+1)} {m : ℕ → ℝ}

noncomputable def layer (X : Records V l) (P : Finset V) (t : ℕ) : ℕ :=
  univ.sup fun r : Fin t => X.layer P r +
    if Disjoint (X.active r \ P) (X.active t \ P) then 1 else 0
termination_by t
decreasing_by exact r.isLt

theorem layer_lower (X : Records V l) (P : Finset V) (h : r < t) :
    X.layer P r + (if Disjoint (X.active r \ P) (X.active t \ P) then 1 else 0)
      ≤ X.layer P t := by
  conv_rhs => rw [layer]
  exact le_sup (f := fun u : Fin t => X.layer P u +
    if Disjoint (X.active u \ P) (X.active t \ P) then 1 else 0)
    (mem_univ (⟨r,h⟩ : Fin t))

theorem layer_mono (X : Records V l) (P : Finset V) : Monotone (X.layer P) := by
  intro r t h
  rcases h.eq_or_lt with he|ht
  · exact le_of_eq (congrArg _ he)
  exact (Nat.le_add_right ..).trans (X.layer_lower P ht)

theorem layer_common (h : r < t) (he : X.layer P r = X.layer P t) :
    ∃ i ∈ X.active r \ P, i ∈ X.active t \ P := by
  rw [← not_disjoint_iff]
  intro hd
  have := X.layer_lower P h
  rw [if_pos hd] at this
  omega

theorem layer_close (h : r ≤ t) {i : V} (hi : i ∈ X.active r)
    (hj : i ∈ X.active t) (hp : i ∉ P) : X.layer P t ≤ X.layer P r + 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [layer]
    refine Finset.sup_le ?_
    intro u _
    have hu := u.isLt
    by_cases e : u.val < r
    · have := X.layer_mono P e.le
      split <;> omega
    · have he := X.interval (le_of_not_gt e) hu.le hi hj
      have hn : ¬ Disjoint (X.active u \ P) (X.active t \ P) :=
        not_disjoint_iff.mpr ⟨i,mem_sdiff.mpr ⟨he,hp⟩,mem_sdiff.mpr ⟨hj,hp⟩⟩
      rw [if_neg hn,Nat.add_zero]
      exact ih u.val hu (le_of_not_gt e) he

theorem cover_layer (X : Records V l) (P : Finset V) (s : Finset ℕ) (k : ℕ) :
    ∃ Q : Finset V, Q.card ≤ 1 ∧
      ∀ t ∈ s, X.layer P t = k → (X.active t \ P).Nonempty →
        ∃ i ∈ X.active t \ P, i ∈ Q := by
  let A := s.filter fun t => X.layer P t = k ∧ (X.active t \ P).Nonempty
  by_cases ha : A.Nonempty
  · have hm := (mem_filter.mp (A.min'_mem ha)).2
    have hn := (mem_filter.mp (A.max'_mem ha)).2
    have e : ∃ i ∈ X.active (A.min' ha) \ P, i ∈ X.active (A.max' ha) \ P := by
      rcases (A.min'_le _ (A.max'_mem ha)).eq_or_lt with he|he
      · obtain ⟨i,hi⟩ := hm.2
        exact ⟨i,hi,he ▸ hi⟩
      · exact layer_common he (hm.1.trans hn.1.symm)
    obtain ⟨i,hi,hj⟩ := e
    refine ⟨{i},by simp,fun t ht hk hp => ?_⟩
    have ht' : t ∈ A := mem_filter.mpr ⟨ht,hk,hp⟩
    have hm := X.interval (A.min'_le _ ht') (A.le_max' _ ht')
      (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
    exact ⟨i,mem_sdiff.mpr ⟨hm,(mem_sdiff.mp hi).2⟩,mem_singleton_self _⟩
  · refine ⟨∅,by simp,fun t ht hk hp => ?_⟩
    exact False.elim (ha ⟨t,mem_filter.mpr ⟨ht,hk,hp⟩⟩)

theorem cover (hw : ∀ t ∈ s, (X.active t \ P).card ≤ w+1)
    (hc : (s.image (X.layer P)).card ≤ a) :
    ∃ Q : Finset V, P ⊆ Q ∧ Q.card ≤ P.card + a ∧
      ∀ t ∈ s, (X.active t \ Q).card ≤ w := by
  choose F hb hs using X.cover_layer P s
  let B := s.image (X.layer P)
  let Q := P ∪ B.biUnion F
  have he : (B.biUnion F).card ≤ a := calc
    _ ≤ ∑ i ∈ B, (F i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ B, 1 := sum_le_sum (fun i _ => hb i)
    _ ≤ a := by simpa using hc
  have hp : P ⊆ Q := subset_union_left
  refine ⟨Q,hp,(card_union_le ..).trans (Nat.add_le_add_left he _),?_⟩
  intro t ht
  have hz : X.active t \ Q ⊆ X.active t \ P := sdiff_subset_sdiff Subset.rfl hp
  by_cases h : (X.active t \ P).Nonempty
  · obtain ⟨i,hi,hj⟩ := hs (X.layer P t) t ht rfl h
    have hi' : i ∈ Q := mem_union_right _ (mem_biUnion.mpr ⟨_,mem_image_of_mem _ ht,hj⟩)
    have hlt : X.active t \ Q ⊂ X.active t \ P :=
      ⟨hz,fun h' => (mem_sdiff.mp (h' hi)).2 hi'⟩
    have := (card_lt_card hlt).trans_le (hw t ht)
    omega
  · have := card_le_card hz
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at this
    omega

end VASS.Linear.Records
