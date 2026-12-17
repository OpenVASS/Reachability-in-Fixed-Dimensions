import Proofs.Upper.Linear.Decompose
import Mathlib.Data.Fintype.Sum

/-! Known affine levels give a common positive direction. The earlier
hits need not occur simultaneously, or even at the same control. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {B : ℕ} {W D : Set I}

/-- Add individual sign witnesses. The empty set uses zero. -/
theorem assemble (s : Finset I)
    (h : ∀ i ∈ s, ∃ v, Kernel A v ∧ (∀ j ∈ W, v j = 0) ∧ 0 < v i ∧ Bounded B v) :
    ∃ v, Kernel A v ∧ (∀ j ∈ W, v j = 0) ∧ (∀ i ∈ s, 0 < v i) ∧ Bounded (s.card*B) v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.zero _,fun _ _ => rfl,by simp,fun _ => Nat.zero_le _⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,hu₀,hu₁,hu₂⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨v,hv,hv₀,hv₁,hv₂⟩ := ih fun _ h' => h _ (Finset.mem_insert_of_mem h')
    refine ⟨_,hv.add hu,fun j hj => ?_,fun j hj => ?_,?_⟩
    · rw [hv₀ j hj,hu₀ j hj]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Nat.add_pos_right _ hu₁
      · exact Nat.add_pos_left (hv₁ j hj) _
    · rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact hv₂.add hu₂

private theorem read_test [DecidableEq I] (W : Set I) [DecidablePred (· ∈ W)]
    (x : I → ℕ) (j : I) :
    read (fun i => if i = j ∧ j ∈ W then 1 else 0) x = if j ∈ W then (x j : ℤ) else 0 := by
  by_cases h : j ∈ W <;> simp [read,h]

theorem separate_hits : SeparateHits := by
  classical
  intro I J _ _ M A W D hm ha B h
  let A' : J ⊕ I → I → ℤ :=
    Sum.elim A (fun j i => if i = j ∧ j ∈ W then 1 else 0)
  have ha' : Fits M A' := by
    rintro (j|j) i
    · exact ha j i
    · simp only [A',Sum.elim_inr]
      split <;> simp [hm]
  let s := Finset.univ.filter (fun i => i ∈ D)
  have hp : ∀ i ∈ s, ∃ v, Kernel A v ∧ (∀ j ∈ W, v j = 0) ∧ 0 < v i ∧ Bounded B v := by
    intro i hi
    obtain ⟨x,hx,hw,he⟩ := h i (Finset.mem_filter.mp hi).2
    have hx' : SmallReadings M A' x := by
      rintro (j|j)
      · exact hx j
      · simp only [A',Sum.elim_inr,read_test]
        split
        · rename_i hj
          simpa using hw j hj
        · simp
    rw [show B = box (Fintype.card I) (Fintype.card (J ⊕ I)) M by
      rw [Fintype.card_sum]] at he
    obtain ⟨v,hv,g,hp,_⟩ := direction_at ha' hx' he
    rw [Fintype.card_sum] at hv
    refine ⟨v,fun j => g (.inl j),fun j hj => ?_,hp,hv⟩
    have e := g (.inr j)
    simp only [A',Sum.elim_inr,read_test,if_pos hj] at e
    exact Int.ofNat_inj.mp e
  obtain ⟨v,hv,g,hp,hb⟩ := assemble s hp
  exact ⟨v,hv,g,fun i hi => hp _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩),
    hb.mono (Nat.mul_le_mul_right _ (Finset.card_le_univ s))⟩

end VASS.Linear
