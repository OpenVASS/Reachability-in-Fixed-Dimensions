import Proofs.Upper.ScanForm.Size
import Proofs.Upper.Assembly.Fit

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

theorem one : 1 ≤ 2^(scanSize K) := Nat.pow_pos (by decide)

theorem bills (s : List (Segment d)) : ∀ j, ((form C J s).bill j).natAbs ≤ 1 := by
  induction s with
  | nil => intro j;nomatch j
  | cons k s ih =>
    rw [form]
    rintro ((_|j)|j)
    · exact le_rfl
    · exact Nat.zero_le _
    · exact ih _

theorem add_size (h : Scan G J V K W S Q T D p q U b s) (hw : W ≤ C) (hc : C ≤ 2^K) :
    Fits (2^(scanSize K)) (form C J s).move := by
  induction h with
  | nil => intro i j;nomatch j
  | @cons k s _ _ _ hk _ _ ih =>
    rw [form]
    rintro i ((_|j)|j)
    · exact (hk.select.1.norm i).trans (hw.trans (hc.trans price))
    · exact step_cost hk _ _
    · exact ih _ _

theorem transfer_size (hk : k.Valid G J V H K W S Q T D) (hc : C ≤ 2^K) :
    Fits (2^(scanSize K)) (transfer k C) := by
  rintro (_|i) j
  · exact Nat.zero_le _
  · rw [transfer]
    split
    · cases j
      · exact one
      · exact Nat.zero_le _
    · cases j
      · simpa using (hc.trans price)
      · exact step_cost hk _ _

theorem body_size (h : Scan G J V K W S Q T D p q U b s) (hc : C ≤ 2^K) :
    Fits (2^(scanSize K)) (form C J s).body := by
  induction h with
  | nil => intro i;nomatch i
  | @cons k s _ _ _ hk _ _ ih =>
    rw [form]
    rintro (t|t) (j|j)
    · cases j with
      | none =>
        change (-(C : ℤ)).natAbs ≤ _
        simpa using hc.trans price
      | some j =>
        apply (steps hk _ (List.take_subset ..) _ j).trans
        exact (Nat.mul_le_mul_right _ ((List.length_take_le ..).trans
          (show t.2.val ≤ K from (Nat.le_of_lt_succ t.2.isLt).trans hk.times))).trans cost
    · change (-(C : ℤ)*(form C J s).bill j).natAbs ≤ _
      rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left _ (bills s j)).trans (by simpa using hc.trans price)
    · exact transfer_size hk hc _ _
    · exact ih _ _

theorem fits (h : Scan G J V K W S Q T D p q U b s) (hc : C ≤ 2^K) (M : Finset (Fin d)) :
    Fits (2^(scanSize K)) ((form C J s).data M).test := by
  rintro t (i|j)
  · change (stockRow ((form C J s).source t) i).natAbs ≤ _
    cases (form C J s).source t
    · exact Nat.zero_le _
    · exact (Assembly.unit_abs _ _).trans one
  · exact body_size h hc _ _

end Scan
end
end VASS.Ordinary.Raw.Terminal
