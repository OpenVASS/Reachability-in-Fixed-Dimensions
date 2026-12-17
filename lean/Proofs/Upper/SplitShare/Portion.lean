import Statements.SplitShare
import Proofs.Upper.ReservedWord.Theorem
import Proofs.Upper.StockShare.Inherit

/-! The new size need only cover the original reciprocal times
a bound for the reciprocal of the fraction. No comparison of
nonzero distances enters this estimate. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

theorem allowance_scaled (hs : 0 ≤ σ) (p : List (Stock d)) :
    allowance (scaled σ p) = σ • allowance p := by
  ext i <;> simp [allowance,expense_scaled hs]

namespace Reservation

@[simp] theorem part_one (Z : Reservation d) : Z.part 1 = Z := by simp [part,scaled]

@[simp] theorem adjusted_one (Z : Reservation d) : Z.adjusted 1 = Z := by simp [adjusted]

theorem part_part (Z : Reservation d) (α β : ℝ) :
    (Z.part α).part β = Z.part (β*α) := by
  simp [part,scaled,Function.comp_def,mul_smul,mul_assoc]

theorem reciprocal (h : 1 ≤ (L+1 : ℝ)*β) (hk : 1 ≤ (k : ℝ)*α)
    (hM : (L+1)*k ≤ M+1) : 1 ≤ (M+1 : ℝ)*(α*β) := by
  have hβ : 0 < β := pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
  have hα : 0 < α := pos_of_mul_pos_right (zero_lt_one.trans_le hk) (by positivity)
  calc
    1 ≤ (L+1 : ℝ)*β*(k*α) := one_le_mul_of_one_le_of_one_le h hk
    _ = (L+1 : ℝ)*k*(α*β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)

theorem Sized.part (h : Z.Sized L) (hk : 1 ≤ (k : ℝ)*α)
    (hM : (L+1)*k ≤ M+1) : (Z.part α).Sized M := by
  have h₀ : k ≠ 0 := by intro he; norm_num [he] at hk
  exact ⟨h.1.trans ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h₀)).trans hM),
    reciprocal h.2.1 hk hM,reciprocal h.2.2 hk hM⟩

theorem Ready.subdivide (hz : Z.Ready G A V T x a b p L)
    (hd : D ⊆ T) (hr : rankOn V D = rankOn V T) (hi : a ≤ i) (hj : j ≤ b)
    (hy : Represents V D (y - σ • x)) (hq : Budget Z.cone (scaled σ p) q)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hα : 0 < α) (hα' : α ≤ 1)
    (hk : 1 ≤ (k : ℝ)*α) (hM : (L+1)*k ≤ M+1) :
    ((Z.part α).adjusted σ).Ready G A V D y i j q M := by
  refine ⟨hz.size.part hk hM,fun l h₁ h₂ =>
    hz.cover l (hi.trans h₁) (h₂.trans hj),?_,?_⟩
  · change Z.cone.admits (scaled α Z.deposit).sum
    rw [sum_scaled]
    exact hz.funds.scale hα.le
  change Share V Z.older D (fees Z.cone) y (allowance q) (allowance (scaled α Z.deposit))
    (σ*Z.credit) (α*Z.share) (α*Z.limit)
  rw [allowance_scaled hα.le]
  apply hz.grant.restrict hd hr hs hs' hα hα' hy
  rw [← allowance_scaled hs.le]
  exact fees_below.mpr hq

end Reservation

theorem split_share : SplitShare := by
  intro d a b i j L M k G A Z V T D x y p q α σ hz
  exact hz.subdivide

end VASS.Ordinary.Raw.Terminal.Redemption
