import Proofs.Upper.ScanForm.Startup

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

variable {B : Sheet d} {r : ℝ} {m : k.Y → ℝ} {y : B.Y → ℝ} {a : Stock d}

theorem start (h : Scan G J V K W S Q T D p q U b s) (hc : W ≤ C)
    {u : Stock d} {ε : ℝ} (ha : Eligible J U a u) (he : 0 < ε) :
    let B := form C J s
    ∃ y : B.Y → ℝ, (∀ j, 0 ≤ y j) ∧ evaluate B.bill y ≤ ε ∧
      (∀ t, 0 < B.valR t a y) ∧ ∀ i ∈ J, 0 < (u + Visits.project B.move y) i := by
  induction h generalizing a u ε with
  | nil =>
    simp only [form]
    refine ⟨0,fun _ => le_rfl,?_,(fun j => nomatch j),?_⟩
    · simpa [evaluate] using he.le
    · rw [zero_blank,add_zero]
      intro i hi
      have ht : i ∈ J \ ∅ := by simpa using hi
      exact (ha.nominal _ ht).trans_le (ha.compare _ ht)
  | @cons k s _ _ _ hk _ _ ih =>
    obtain ⟨r,hr,hrε,hl⟩ := small C ha he
    obtain ⟨y,hy,hb,ht,hj⟩ := ih (eligible hc hk ha hr hl) hr
    let B := form C J s
    simp only [form]
    refine ⟨pack B k r 0 y,?_,?_,?_,?_⟩
    · rintro ((_|j)|j)
      · exact hr.le
      · exact le_rfl
      · exact hy j
    · rw [bill_eval]
      exact (add_le_add le_rfl hb).trans hrε
    · rintro (t|t)
      · rw [head_eval]
        have hh := (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb)
          (Nat.cast_nonneg C : (0 : ℝ) ≤ C)).trans_lt (hl _ t.1.property)
        simpa [evaluate] using sub_pos.mpr hh
      · rw [tail_eval]
        exact ht t
    · rw [shift_eval,show Visits.project (k.stepSum k.part.stops) (0 : k.Y → ℝ) = 0 from
        by ext; simp [Visits.project,evaluate],add_zero,← add_assoc]
      exact hj

theorem init (h : Scan G J V K W S Q T D p q U b s) (hc : W ≤ C) (hv : Supported J V) :
    ((form C J s).data (J \ U)).Initialize J := by
  intro a ha
  have he : Eligible J U a a := ⟨fun i _ => ha.1 i,ha.2,fun _ _ => le_rfl⟩
  obtain ⟨y,hy,_,ht,hj⟩ := start h hc he zero_lt_one
  refine ⟨y,⟨?_,?_⟩,?_,hj⟩
  · rintro (i|j)
    · exact ha.1 i
    · exact hy j
  · intro t
    rw [sheet_eval]
    exact ht t
  · intro i
    by_cases hi : i ∈ J
    · exact (hj _ hi).le
    · change 0 ≤ a i + Visits.project (form C J s).move y i
      rw [hv _ (span h y) i hi,add_zero]
      exact ha.1 i

end Scan
end
end VASS.Ordinary.Raw.Terminal
