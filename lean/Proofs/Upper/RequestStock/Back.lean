import Proofs.Upper.RequestStock.Limit

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

/-- An entrance covering the request and every prefix debit suffices.
Cap it by the original feasible entrance, independently on each row. -/
noncomputable def reduce (R : Finset (Fin d)) (x y : Stock d) (q : List (Stock d)) :
    Stock d := fun i => if i ∈ R then x i else min (x i) (y i + expense q i)

theorem reduce_request (hp : Ledger.Paid T x q) (hy : ∀ i ∈ T, 0 ≤ y i) :
    Request T R x (reduce R x y q) := by
  constructor
  · intro i hi
    unfold reduce
    split
    · exact hp.start hi
    exact le_min (hp.start hi) (add_nonneg (hy i hi) (expense_nonneg q i))
  · intro i _
    unfold reduce
    split
    · exact le_rfl
    exact min_le_left ..
  · exact fun _ hi => if_pos hi

theorem reduce_cases (R : Finset (Fin d)) (x y : Stock d) (q : List (Stock d)) (i : Fin d) :
    reduce R x y q i = x i ∨ reduce R x y q i = y i + expense q i := by
  unfold reduce
  split
  · exact .inl rfl
  exact min_choice ..

theorem reduce_paid (R : Finset (Fin d)) (hp : Ledger.Paid T x q)
    (hy : ∀ i ∈ T, 0 ≤ y i) : Ledger.Paid T (reduce R x y q) q := by
  intro u hu i hi
  rcases reduce_cases R x y q i with h|h
  · rw [h]
    exact hp _ hu _ hi
  rw [h]
  linarith only [hy i hi,debit hu i,(abs_le.mp (Ledger.abs_sum q i)).1]

theorem reduce_exit (R : Finset (Fin d)) (he : ∀ i ∈ T, y i ≤ (x+q.sum) i) :
    ∀ i ∈ T, y i ≤ (reduce R x y q + q.sum) i := by
  intro i hi
  rw [Pi.add_apply]
  rcases reduce_cases R x y q i with h|h
  · rw [h]
    exact he _ hi
  rw [h]
  linarith only [(abs_le.mp (Ledger.abs_sum q i)).1]

theorem reduce_cost (ha : 0 ≤ α) (hl : ∀ i ∈ R, x i ≤ α)
    (hy : ∀ i ∈ T, 0 ≤ y i) (hq : travel T q ≤ K * mass T y)
    (hc : mass T y ≤ requestCost d K n * α) :
    mass T (reduce R x y q) ≤ requestCost d K (n+1) * α := by
  have hg : mass T (reduce R x y q) ≤ mass T ((fun _ => α) + (y + expense q)) := by
    apply mass_le
    intro i hi
    simp only [Pi.add_apply,reduce]
    split
    · rename_i hm
      exact (hl i hm).trans
        (le_add_of_nonneg_right (add_nonneg (hy i hi) (expense_nonneg _ _)))
    exact (min_le_right ..).trans (le_add_of_nonneg_left ha)
  rw [mass_add,mass_add] at hg
  unfold travel at hq
  apply le_trans _ (price ha hc)
  rw [add_mul (1 : ℝ),one_mul]
  exact hg.trans (add_le_add (mass_const ha) (add_le_add le_rfl hq))

end Retain
end VASS.Ordinary.Raw.Terminal
