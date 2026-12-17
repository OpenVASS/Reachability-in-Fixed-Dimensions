import Proofs.Upper.Accounting.Gap
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! One activation shrinks the set of pending sites and leaves
enough indices for all further choices. -/

namespace VASS.Scan

variable {I P : Type} [Fintype I] [Fintype P]
    {R : ℕ → ℕ} {s t : Band P I} {z : List (Mark I)} {p : P}
    {W : P → Finset I} {valid : P → Mark I → Prop}

omit [Fintype I] in
theorem Band.drop (h : ∀ q, q ≠ p → t.pending q = s.pending q)
    (g : t.pending p ⊂ s.pending p) : t.count < s.count := by
  unfold count
  apply Finset.sum_lt_sum
  · intro q _
    by_cases he : q = p
    · subst q
      exact (Finset.card_lt_card g).le
    · rw [h _ he]
  · exact ⟨p,Finset.mem_univ p,Finset.card_lt_card g⟩

theorem Refines.drop (h : Refines R s t p z) : t.count < s.count :=
  Band.drop h.2.2.2.1 h.2.2.2.2.1

theorem Refines.subset (h : Refines R s t p z) (q : P) : t.pending q ⊆ s.pending q := by
  by_cases e : q = p
  · subst q;exact h.2.2.2.2.1.1
  · rw [h.2.2.2.1 _ e]

theorem refine_hit (hr : StrictMono R) (h : Safe R W valid s) (e : Hit R s p z) :
    ∃ t, Refines R s t p z := by
  classical
  obtain ⟨i,hi,x,hx,hxi⟩ := e
  have hc : 0 < s.count := by
    have he := Finset.single_le_sum (f := fun q => (s.pending q).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    exact (Finset.card_pos.mpr ⟨i,hi⟩).trans_le he
  have hs := h.1
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [hn] at hs
  obtain ⟨a,b,ha,hw,hb,hg⟩ := gap_step hr.monotone z hs
  let T := (s.pending p).filter (fun j => ∀ y ∈ z, y j ≤ R a)
  let t : Band P I := ⟨a+1,b,Function.update s.pending p T⟩
  have ht : t.pending p = T := by simp [t]
  have h₁ : ∀ q, q ≠ p → t.pending q = s.pending q :=
    fun _ he => Function.update_of_ne he _ _
  have h₂ : t.pending p ⊂ s.pending p := by
    rw [ht]
    refine ⟨Finset.filter_subset ..,fun he => ?_⟩
    have h₃ := (Finset.mem_filter.mp (he hi)).2 x hx
    have h₄ := hr (show a < s.high by omega)
    omega
  have hd := Band.drop h₁ h₂
  rw [hn] at hd
  refine ⟨t,ha.trans_lt (Nat.lt_succ_self _),hb,?_,h₁,h₂,?_,?_⟩
  · exact (Nat.add_le_add_left (width_mono _ (Nat.le_of_lt_succ hd)) _).trans hw
  · rw [ht]
    exact fun j hj => (Finset.mem_filter.mp hj).2
  · rw [ht]
    intro j hj he
    exact (hg j).resolve_left fun g => he (Finset.mem_filter.mpr ⟨hj,g⟩)

end VASS.Scan
