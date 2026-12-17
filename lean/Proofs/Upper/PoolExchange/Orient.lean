import Statements.PoolExchange
import Proofs.Upper.FacePair.Theorem

/-! On losing one rank, any coordinate distinguishing the pair
recovers the entire old projection. Its unit difference bounds
the coefficient of either orientation. -/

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

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}

theorem recover_rank (hr : R ⊆ D) (hq : rankOn V R + 1 = rankOn V D)
    (hx : x ∈ V) (hy : y ∈ V) (he : ∀ i ∈ R, x i = y i)
    (hi : i₀ ∈ D) (hn : x i₀ ≠ y i₀) : Determines V (insert i₀ R) D := by
  have h₁ := Finset.subset_insert i₀ R
  have h₂ := Finset.insert_subset hi hr
  have h₃ : rankOn V R ≠ rankOn V (insert i₀ R) :=
    fun h => hn (((rank_iff h₁).mp h) _ hx _ hy he _ (Finset.mem_insert_self ..))
  apply (rank_iff h₂).mp
  have := rankOn_mono V h₁
  have := rankOn_mono V h₂
  omega

theorem single_cost_le (p : List (Stock d)) :
    travel Finset.univ [p.sum] ≤ travel Finset.univ p :=
  mass_le (fun i _ => (Preserves.single p).2 i)

theorem orient_pair : OrientPair := by
  rintro d V D R x y z hr hq hx hy hz he ⟨i,hi,hd⟩ hs
  have h₁ : 0 < |x i-y i| := zero_lt_one.trans_le hd
  have hn := abs_pos.mp h₁
  have hh := recover_rank hr hq hx hy he hi (sub_ne_zero.mp hn)
  let a := z i / (x i-y i)
  have hcost : |a| ≤ travel Finset.univ [z] := by
    rw [show |a| = |z i| / |x i-y i| from abs_div ..]
    apply (div_le_self (abs_nonneg _) hd).trans
    simpa only [expense_cons,expense_nil,add_zero,variation] using
      le_travel (Finset.mem_univ i) [z]
  have h : ∀ j ∈ D, (a • x) j = (a • y + z) j := by
    apply hh _ (V.smul_mem _ hx) _ (V.add_mem (V.smul_mem _ hy) hz)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [← sub_eq_iff_eq_add',← mul_sub]
      exact div_mul_cancel₀ _ hn
    simp only [Pi.add_apply,Pi.smul_apply,he j hj,hs j hj,add_zero]
  refine ⟨|a|,abs_nonneg _,hcost,?_⟩
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]; exact .inl h
  rw [abs_of_nonpos ha]
  right
  intro j hj
  rw [neg_smul,neg_smul,Pi.add_apply,Pi.neg_apply,Pi.neg_apply,h j hj,Pi.add_apply]
  abel

end VASS.Ordinary.Raw.Terminal.Redemption
