import Proofs.Upper.HalfMachine.Policy
import Proofs.Upper.EvenMachine.Correct
import Proofs.Upper.BinaryInput.Program

/-! At most one dimension contributes to the clock. The witness
coefficient is chosen before the selector and before any input. -/

namespace VASS.Ordinary.HalfMachine

open Numerical EvenMachine
open scoped Classical

variable {p : ℕ → Prop} {w : Word} {d : ℕ}

theorem clock_of_valid (hd : p d) (hv : valid d w) :
    clock p w = WidthPadding.index d := by
  have hl := valid_width hv
  unfold clock WidthPadding.index ceilingIndex
  rw [unique_sum _ d _ _,if_pos (by omega : d < w.length+1),if_pos ⟨hd,hv⟩]
  · omega
  · intro i hi
    refine if_neg ?_
    rintro ⟨_,A,ha⟩
    obtain ⟨B,hb⟩ := hv
    exact hi (width_eq (ha.trans hb.symm))

theorem clock_of_miss (h : ¬ ∃ d, p d ∧ valid d w) : clock p w = 3 := by
  have hz : ∀ i, ¬ (p i ∧ valid i w) := fun i hi => h ⟨i,hi⟩
  unfold clock
  rw [unique_sum _ 0 (fun i _ => if_neg (hz i)) _]
  simp [hz]

theorem clock_bounds (p : ℕ → Prop) (w : Word) :
    3 ≤ clock p w ∧ clock p w ≤ w.length+3 := by
  by_cases h : ∃ d, p d ∧ valid d w
  · obtain ⟨d,hd,hv⟩ := h
    rw [clock_of_valid hd hv]
    have := valid_width hv
    unfold WidthPadding.index ceilingIndex
    omega
  · rw [clock_of_miss h]
    omega

theorem clock_one (d : ℕ) (w : Word) :
    clock (· = d) w ≤ WidthPadding.index d := by
  by_cases hv : valid d w
  · exact (clock_of_valid (p := (· = d)) rfl hv).le
  · rw [clock_of_miss (by simpa using hv)]
    exact le_max_left _ _

theorem clock_word (w : Word) : clock (fun _ => True) w = Binary.wordIndex w := by
  cases hw : Binary.decodeInstance w with
  | none =>
    have hm : ¬ ∃ d, True ∧ valid d w := by
      rintro ⟨d,_,A,rfl⟩
      rw [decode_pack] at hw
      contradiction
    rw [clock_of_miss (p := fun _ => True) hm]
    simp [Binary.wordIndex,Binary.inputLevel,hw]
  | some pair =>
    obtain ⟨d,A⟩ := pair
    have hv : valid d w := ⟨A,(pack_eq A).trans (Binary.decode_canonical hw)⟩
    rw [clock_of_valid (p := fun _ => True) trivial hv]
    simp [Binary.wordIndex,Binary.inputLevel,hw]

theorem correct :
    ∃ c, ∀ p w, selected p w ↔ reply p w (cutoff (clock p w) c w.length) = true := by
  obtain ⟨c,hc⟩ := WidthPadding.all_witness even_bound
  refine ⟨c,fun p w => ?_⟩
  have spec (n : ℕ) : reply p w n = true ↔ accepts p w n := by
    by_cases h : accepts p w n <;> simp [reply,h]
  rw [spec]
  constructor
  · rintro ⟨d,hd,A,rfl,hr⟩
    have hv : valid d (pack A) := ⟨A,rfl⟩
    rw [clock_of_valid hd hv]
    obtain ⟨v,hv',hl⟩ := hc d A trivial hr
    exact ⟨d,Nat.lt_succ_of_le (valid_width hv),hd,A,rfl,v,hv',
      hl.trans (F_mono _ (elementary_mono _ (size_bounds A).1))⟩
  · rintro ⟨d,_,hd,A,he,hs⟩
    exact ⟨d,hd,A,he,hs.reachable⟩

end VASS.Ordinary.HalfMachine
