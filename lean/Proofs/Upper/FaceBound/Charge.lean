import Statements.FaceBound
import Proofs.Upper.Linear.Coefficients

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Fin d → ℕ}

variable {J : Type} {A : J → Price d} {δ E M B : ℕ} {i : Fin d}

theorem price_mark (f : Price d) (x : Fin d → ℕ) :
    evaluate f (liftMark x) = (read f x : ℝ) := by
  simp [evaluate,liftMark,read]

theorem Defines.cone (hd : Defines A H) (hx : Kernel A x) : liftMark x ∈ cone H := by
  refine ⟨(hd _).mpr (fun j => ?_),fun _ => Nat.cast_nonneg _⟩
  rw [price_mark,hx j,Int.cast_zero]

theorem bounded_piece (hd : Defines A H) (hi : Vanishes H f i)
    (hx : Kernel A x) (hb : Bounded B x) :
    x i ≤ B * (read f x).natAbs := by
  by_cases he : read f x = 0
  · have hz := hi _ ⟨hd.cone hx,by rw [price_mark,he,Int.cast_zero]⟩
    change (x i : ℝ) = 0 at hz
    rw [show x i = 0 by exact_mod_cast hz]
    exact Nat.zero_le _
  · exact (hb i).trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr he))

theorem charge_add (hd : Defines A H) (hf : Above H f ∨ Below H f)
    (hx : Kernel A x) (hy : Kernel A y) :
    (read f x + read f y).natAbs = (read f x).natAbs + (read f y).natAbs := by
  have hp : (0 ≤ read f x ∧ 0 ≤ read f y) ∨ (read f x ≤ 0 ∧ read f y ≤ 0) := by
    rcases hf with h | h
    · have a := h _ (hd.cone hx)
      have b := h _ (hd.cone hy)
      rw [price_mark] at a b
      exact .inl ⟨by exact_mod_cast a,by exact_mod_cast b⟩
    · have a := h _ (hd.cone hx)
      have b := h _ (hd.cone hy)
      rw [price_mark] at a b
      exact .inr ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  rcases hp with ⟨a,b⟩ | ⟨a,b⟩
  · exact Int.natAbs_add_of_nonneg a b
  · exact Int.natAbs_add_of_nonpos a b

end VASS.Linear.Grouping
