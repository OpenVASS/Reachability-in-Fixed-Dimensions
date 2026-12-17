import Proofs.Upper.LinearMargin.Budget
import Statements.Trim

namespace VASS.Ordinary.Raw.Reward

open Chain Rounding
variable {d m L M N B D E F K T X H p q r : ℕ} {J : Journey d}
    {G W w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Chart d} {σ : ℤ} {z : Row d}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y : Config d}

open Linear Interior

namespace Trim

def matrix (C : Fin m → List (Arc d)) (z : Row d) (i : Fin d) : Fin m ⊕ Unit → ℤ :=
  Sum.elim (values C i) (fun _ => -z i)

theorem eval (v : Fin m ⊕ Unit → ℕ) (i : Fin d) :
    read (matrix C z i) v = volume C (v ∘ Sum.inl) i - (v (.inr ()) : ℤ)*z i := by
  rw [matrix,read_pair,read_values]
  simp [Linear.read,sub_eq_add_neg,mul_comm]

theorem reduce (hL : 0 < L) (hd : d ≤ L) (hm : m ≤ L) (hf : Fits (L*L) (values C))
    (hz : ∀ i, (z i).natAbs ≤ L*L)
    (hb : ∀ i, (volume C n i - (N : ℤ)*z i).natAbs ≤ B) :
    ∃ (P : ℕ) (u : Fin m → ℕ), P ≤ N ∧ Bounded (B*expansion (L+1)) u ∧
      ∀ i, volume C n i = (P : ℤ)*z i + volume C u i := by
  let v : Fin m ⊕ Unit → ℕ := Sum.elim n (fun _ => N)
  have h₁ : Fits (L*L) (matrix C z) := by
    rintro i (j|j)
    · exact hf _ _
    · simpa [matrix] using hz i
  have h₂ : SmallReadings B (matrix C z) v := by
    intro i
    rw [eval]
    exact hb i
  obtain ⟨r,hr,he,hu⟩ := linear_rhs h₁ (Nat.mul_pos hL hL) h₂
  rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_fin] at hu
  have hr' : r (.inr ()) ≤ N := hr _
  refine ⟨N-r (.inr ()),r ∘ Sum.inl,Nat.sub_le ..,fun t => (hu (.inl t)).trans
    (Nat.mul_le_mul_left _ (factor_le (by omega) (by omega)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))),?_⟩
  intro i
  have h := he i
  rw [eval,eval] at h
  change _ = volume C n i - (N : ℤ)*z i at h
  rw [Nat.cast_sub hr',sub_mul]
  omega

end Trim
end VASS.Ordinary.Raw.Reward
