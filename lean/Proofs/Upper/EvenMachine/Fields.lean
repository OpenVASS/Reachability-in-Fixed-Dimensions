import Statements.EvenWords
import Proofs.Upper.EvenMachine.Short
import Proofs.Upper.EvenHard.Count
import Proofs.Complexity.Encoding

/-! Concatenation is a bounded sum on binary payloads.
The writer for a signed difference chooses the sign by a
comparison. Equal fields always write positive zero. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}
variable {d m z y N l c B t j u : X → ℕ}

theorem vector_concat {α : Type} (write : α → Word) (n : ℕ) (f : ℕ → α) :
    vector write n (fun i => f i.val) = concat (fun i => write (f i)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [vector,concat_succ]
    exact congrArg (write (f 0) ++ ·) (ih (fun i => f (i+1)))

theorem sequence_concat {α : Type} (write : α → Word) (n : ℕ) (f : ℕ → α) :
    sequence write (List.ofFn (fun i : Fin n => f i.val)) =
      concat (fun i => write (f i)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,sequence,concat_succ]
    exact congrArg (write (f 0) ++ ·) (ih (fun i => f (i+1)))

theorem signed_diff (u v : ℕ) :
    signed ((u:ℤ)-v) = [decide (u < v)] ++ magnitude ((u-v)+(v-u)) := by
  by_cases h : u < v
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ v from h)
    rw [show (u:ℤ)-v = Int.negSucc t by omega,show u-v+(v-u) = t+1 by omega]
    simp [h,signed]
  · rw [show (u:ℤ)-v = Int.ofNat (u-v) from (Int.ofNat_sub (Nat.le_of_not_lt h)).symm,show u-v+(v-u) = u-v by omega]
    simp [h,signed]

theorem sign_written (hf : Computes 3 V f) (hg : Computes 3 V g) :
    Written 3 V (fun x => [decide (f x < g x)]) := by
  constructor
  · exact .const 1
  · have he : (fun x => payload [decide (f x < g x)]) =
        fun x => if f x < g x then 1 else 0 := by
      funext x
      by_cases h : f x < g x <;> simp [payload,h]
    rw [he]
    exact (Test.lt hf hg).indicator

end VASS.Ordinary.EvenMachine
