import Statements.RequestStock
import Proofs.Upper.RetainStock.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

theorem Ceiling.entry (h : Ceiling R x cs α) (hi : i ∈ R) : x i ≤ α := by
  simpa using h _ List.nil_prefix _ hi

theorem Ceiling.tail (h : Ceiling R x (C::cs) α) : Ceiling R (x+C.moves.sum) cs α := by
  intro us hu i hi
  obtain ⟨vs,rfl⟩ := hu
  simpa only [moves_cons,List.sum_append,add_assoc] using h (C::us) ⟨vs,rfl⟩ i hi

theorem Ceiling.left (h : Ceiling R x (cs++ds) α) : Ceiling R x cs α :=
  fun _ hu => h _ (List.prefix_append_of_prefix hu)

theorem Ceiling.right (h : Ceiling R x (cs++ds) α) : Ceiling R (x+(moves cs).sum) ds α := by
  intro us hu i hi
  simpa only [moves_append,List.sum_append,add_assoc] using
    h (cs++us) ((List.prefix_append_right_inj cs).mpr hu) i hi

theorem mass_const (ha : 0 ≤ α) : mass T (fun _ => α) ≤ d * α := by
  have ht : T.card ≤ d := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  simpa [mass] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (T.card : ℝ) ≤ d) ha

theorem requestCost.step (d K n : ℕ) :
    d + (1+K)*requestCost d K n ≤ requestCost d K (n+1) := by
  have h : 1 ≤ requestCost d K n := Nat.pow_pos (by omega)
  rw [show requestCost d K (n+1) = (d+K+2)*requestCost d K n from pow_succ' _ _]
  nlinarith only [Nat.mul_le_mul_left d h]

theorem requestCost.mono (h : a ≤ b) : requestCost d K a ≤ requestCost d K b :=
  Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h)

theorem price (ha : 0 ≤ α) (hc : mass T y ≤ requestCost d K n * α) :
    d * α + (1+(K : ℝ)) * mass T y ≤ requestCost d K (n+1) * α := by
  have h : (d : ℝ) + (1+K)*requestCost d K n ≤ requestCost d K (n+1) := by
    exact_mod_cast requestCost.step d K n
  apply le_trans _ (mul_le_mul_of_nonneg_right h ha)
  rw [add_mul (d : ℝ),mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity))

end Retain
end VASS.Ordinary.Raw.Terminal
