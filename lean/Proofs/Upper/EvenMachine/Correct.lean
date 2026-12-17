import Proofs.Upper.EvenMachine.Policy
import Proofs.Upper.EvenHalf.Theorem

/-! Unique decoding makes at most one term contribute to the
index. The witness bound applies at the input bit length by
monotonicity. A short accepting run always proves reachability. -/

namespace VASS.Ordinary.EvenMachine

open Numerical
open scoped Classical

variable {p : ℕ → Prop} {w : Word} {d : ℕ}

theorem unique_sum (f : ℕ → ℕ) (d : ℕ) (h : ∀ i, i ≠ d → f i = 0) (n : ℕ) :
    sum f n = if d < n then f d else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,ih]
    by_cases e : n = d
    · simp [e]
    rw [h _ e, Nat.add_zero]
    split <;> split <;> first | rfl | omega

theorem clock_valid (hp : Selects p) (hd : p d) (hv : valid d w) :
    clockIndex p w = d/2 := by
  have he := (hp.1 d hd).1
  have hl := valid_width hv
  unfold clockIndex
  rw [unique_sum _ d _ _,if_pos (by omega : d < w.length+1),if_pos ⟨hd,hv⟩]
  · omega
  · intro i hi
    refine if_neg ?_
    rintro ⟨_,⟨A,ha⟩⟩
    obtain ⟨B,hb⟩ := hv
    exact hi (width_eq (ha.trans hb.symm))

theorem clock_empty (h : ¬ ∃ d, p d ∧ valid d w) : clockIndex p w = 3 := by
  have hz : ∀ i, ¬ (p i ∧ valid i w) := fun i hi => h ⟨i,hi⟩
  unfold clockIndex
  rw [unique_sum _ 0 (fun i _ => if_neg (hz i)) _]
  simp [hz]

theorem clock_range (hp : Selects p) (w : Word) :
    3 ≤ clockIndex p w ∧ clockIndex p w ≤ w.length+3 := by
  by_cases h : ∃ d, p d ∧ valid d w
  · obtain ⟨d,hd,hv⟩ := h
    rw [clock_valid hp hd hv]
    have := valid_width hv
    have := (hp.1 d hd).1
    omega
  · rw [clock_empty h]
    omega

theorem clock_fixed (hd : eligible d) (w : Word) :
    clockIndex (· = d) w ≤ d/2 := by
  by_cases hv : valid d w
  · exact le_of_eq (clock_valid (selects_one hd) rfl hv)
  · rw [clock_empty (by simpa using hv)]
    have := hd.1
    omega

theorem policy_correct : PolicyCorrect := by
  obtain ⟨c,hc⟩ := even_bound
  refine ⟨c,fun p hp w => ?_⟩
  have spec (n : ℕ) : reply p w n = true ↔ accepts p w n := by
    by_cases h : accepts p w n <;> simp [reply,h]
  rw [spec]
  constructor
  · rintro ⟨d,hd,A,rfl,hr⟩
    have hv : valid d (pack A) := ⟨A,rfl⟩
    rw [clock_valid hp hd hv]
    obtain ⟨v,hv',hl⟩ := hc d A (hp.1 d hd) hr
    exact ⟨d,Nat.lt_succ_of_le (valid_width hv),hd,A,rfl,v,hv',
      hl.trans (F_mono _ (elementary_mono _ (size_bounds A).1))⟩
  · rintro ⟨d,_,hd,A,he,hs⟩
    exact ⟨d,hd,A,he,hs.reachable⟩

end VASS.Ordinary.EvenMachine
