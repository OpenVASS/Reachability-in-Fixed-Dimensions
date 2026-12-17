import Statements.RealPrice
import Proofs.Upper.IntegralPrice.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}
variable {x : K → ℝ}

namespace Rays

noncomputable def issue (m : K → ℕ) (t : K → Term d I J) (a : K) : Term d I J :=
  { t a with
    query := { (t a).query with word := if m a = 0 then [] else (t a).query.word }
    offset := if m a = 0 then 0 else (t a).offset }

def positive (m : K → ℕ) (a : K) := max 1 (m a)

theorem issue_eq (h : m a ≠ 0) (t : K → Term d I J) : issue m t a = t a := by
  simp [issue,h]

theorem initial_eq (t : K → Term d I J) (m : K → ℕ) (L M : ℕ) :
    beginAt (issue m t) (positive m) L M = beginAt t m L M := by
  funext a
  by_cases h : m a = 0
  · simp [issue,positive,h,beginAt,copies_succ]
  · rw [beginAt,issue_eq h,positive,max_eq_right (Nat.pos_of_ne_zero h)]
    rfl

variable [Fintype I]

theorem ready (h : (t a).Ready L R b) (m : K → ℕ) : (issue m t a).Ready L R b := by
  by_cases hm : m a = 0
  · obtain ⟨hq,hl,_⟩ := h
    have hw : (issue m t a).query.word = [] := by simp [issue,hm]
    refine ⟨⟨hq.edges,hq.updates,hq.tests,?_⟩,hl,?_⟩
    · rw [hw]
      exact hq.allowed.empty
    intro n _ _ w hs
    have he := hs.length
    rw [hw,List.length_nil,Nat.mul_zero] at he
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
    simp [reserve,value,issue,hm]
  · rwa [issue_eq hm]

omit [Fintype I] in
theorem small (h : (t a).query.Small M) (m : K → ℕ) : (issue m t a).query.Small M := by
  refine ⟨?_,h.2⟩
  by_cases hm : m a = 0
  · simp [issue,hm]
  · rw [issue_eq hm];exact h.1

variable [Fintype K] [Fintype O] [Fintype P]

theorem gain_eq (t : K → Term d I J) (m : K → ℕ) (L M : ℕ) :
    gain (issue m t) (positive m) (beginAt t m L M) = gain t m (beginAt t m L M) := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : m a = 0
  · simp [Term.gain,value,issue,positive,h]
  rw [issue_eq h,positive,max_eq_right (Nat.pos_of_ne_zero h)]

theorem rules [Fintype J] (h : Rules S t A U b θ E M D R) (m : K → ℕ) :
    Rules S (issue m t) A U b θ E M D R := by
  have st := h.static
  exact ⟨h.valid,h.tests,h.rows,fun a => ready (h.ready a) m,h.counters,
    fun a => small (h.small a) m,h.limited,
    ⟨st.count,st.bound,st.common,st.localRows,st.cancel,st.refine⟩,
    h.floor,h.rate,h.precision⟩

end Rays

end VASS.Ordinary.Travel.Pricing.Shorten
