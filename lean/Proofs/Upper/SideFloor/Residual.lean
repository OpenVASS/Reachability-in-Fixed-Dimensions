import Proofs.Upper.GapReserve.Pieces

/-! The positive part of a deferred residual is bounded by the old
variation and by one share of the silent reserve. Postponing it across a
word with that much room preserves the total and every variation bound. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L u t n m : ℕ} {A B : ℝ} {b : Stock d}


namespace Held

theorem residual_sum (h : Held K T R (4*u) x p b) (he : Preserves p (q++r))
    (hr : ∀ i ∈ R, r.sum i ≤ 0) (hi : i ∈ T) : u * r.sum i ≤ b i := by
  by_cases hj : i ∈ R
  · rw [h.direction.2 i hj]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hr i hj)
  have hl := (h.large_left (Finset.mem_sdiff.mpr ⟨hi,hj⟩)).1
  have he' := (he.2 i).trans (le_travel hi p)
  rw [expense_append,Pi.add_apply] at he'
  have hv : r.sum i ≤ travel T p := (le_abs_self _).trans ((abs_sum _ _).trans
    ((le_add_of_nonneg_left (expense_nonneg q i)).trans he'))
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans hl

theorem residual (h : Held K T R (4*u) x p b) (he : Preserves p (q++[z]))
    (hr : ∀ i ∈ R, z i ≤ 0) (hi : i ∈ T) : u * z i ≤ b i := by
  simpa using h.residual_sum he (by simpa using hr) hi

theorem settle (h : Held K T R (4*u) x p b) (he : Preserves p (q++[z]))
    (hp : Ledger.Paid R x q) (hw : Ledger.Paid T (x+p.sum) w)
    (hh : ∀ v, v <+: w → ∀ i ∈ T, z i ≤ (x+p.sum) i + v.sum i) :
    Preserves (p++w) (q++w++[z]) ∧ Ledger.Paid T x (q++w++[z]) := by
  have hs : q.sum + z = p.sum := by simpa using he.1
  have hv : expense q + expense [z] ≤ expense p := by
    rw [← expense_append];exact he.2
  have hq := (h.delay he hp).1.mono (y := x)
    (fun _ hi => sub_le_self _ (h.nonneg hi))
  have ht : Ledger.Paid T (x+q.sum) w := by
    intro v hh' i hi
    have h₀ := hh _ hh' i hi
    rw [← hs,Pi.add_apply,Pi.add_apply] at h₀
    rw [Pi.add_apply]
    linarith only [h₀]
  have ht' := hq.append ht
  constructor
  · constructor
    · rw [List.sum_append,List.sum_append,List.sum_append,List.sum_singleton,← hs,
        add_right_comm q.sum]
    · rw [expense_append,expense_append,expense_append,add_right_comm (expense q)]
      exact add_le_add hv le_rfl
  · apply ht'.append
    apply Ledger.Paid.single (fun _ hi => ht'.finish hi)
    intro i hi
    rw [List.sum_append,← add_assoc,add_right_comm _ w.sum,add_assoc x,hs]
    exact hw.finish hi

theorem settle_reserved (h : Held K T R (4*u) x p b) (hu : 1 ≤ u)
    (he : Preserves p (q++[z])) (hr : ∀ i ∈ R, z i ≤ 0)
    (hp : Ledger.Paid R x q) (hw : Ledger.Paid T (x+p.sum) w)
    (hh : ∀ v, v <+: w → ∀ i ∈ T \ R, b i ≤ u * ((x+p.sum) i + v.sum i)) :
    Preserves (p++w) (q++w++[z]) ∧ Ledger.Paid T x (q++w++[z]) := by
  apply h.settle he hp hw
  intro v hv i hi
  by_cases hj : i ∈ R
  · exact (hr i hj).trans (hw v hv i hi)
  exact le_of_mul_le_mul_left ((h.residual he hr hi).trans
    (hh _ hv i (Finset.mem_sdiff.mpr ⟨hi,hj⟩))) (Nat.cast_pos.mpr hu)

theorem settle_floor (h : Held K T R (4*u) x p b)
    (he : Preserves p (q++[z])) (hr : ∀ i ∈ R, z i ≤ 0)
    (hp : Ledger.Paid R x q) (hw : Ledger.Paid T (x+p.sum) w)
    (hv : travel T p ≤ B)
    (hh : ∀ v, v <+: w → ∀ i ∈ T \ R, B ≤ (x+p.sum) i + v.sum i) :
    Preserves (p++w) (q++w++[z]) ∧ Ledger.Paid T x (q++w++[z]) := by
  apply h.settle he hp hw
  intro v hv' i hi
  by_cases hj : i ∈ R
  · exact (hr i hj).trans (hw v hv' i hi)
  have he' := (he.2 i).trans ((le_travel hi p).trans hv)
  rw [expense_append,Pi.add_apply] at he'
  have hz : z i ≤ expense [z] i := by simpa [expense,variation] using le_abs_self (z i)
  exact hz.trans (((le_add_of_nonneg_left (expense_nonneg q i)).trans he').trans
    (hh _ hv' i (Finset.mem_sdiff.mpr ⟨hi,hj⟩)))

end Held
end VASS.Ordinary.Raw.Terminal.Redemption
