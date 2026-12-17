import Proofs.Upper.NestedBatch.Gather

/-! The exponent uses only the entry size. It pays for the jobs,
the inherited tests and a fixed elementary reserve for the base. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c f g p q r k m h z t Y M : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d} {Z : ScanTask d} {Q : ℕ → ℕ → Prop}

theorem joint_price (a g : ℕ) : ∃ c, ∀ d l n k L z, d ≤ n → l ≤ n → z ≤ n*n →
    let h := elementary g n + 1
    (F k)^[a*h*(jointSteps d l h z + 1)] (n+L+a) ≤ scanPrice c k n L := by
  have f := elementary_start (id : ℕ → ℕ)
  have h := (f.elementary g).add (.const 1)
  have base := ((Within.const 4).mul f).add (.const 8)
  have left := base.pow ((f.add f).mul f)
  have right := base.pow ((f.mul f).add (f.mul h))
  obtain ⟨c,hc⟩ := (((Within.const a).mul h).mul ((left.mul right).add (.const 1))).add (.const a)
  refine ⟨c,?_⟩
  intro d l n k L z hd hl hz B
  have pow (x y : ℕ) (h : x ≤ y) : Scan.width d x ≤ Scan.width n y := by
    apply (Scan.width_mono d h).trans
    exact Nat.pow_le_pow_left (by omega : 4*d+8 ≤ 4*n+8) _
  have e : jointSteps d l B z ≤ jointSteps n n B (n*n) := Nat.mul_le_mul
    (pow _ _ (Nat.mul_le_mul (Nat.add_le_add hd hd) hl))
    (pow _ _ (Nat.add_le_add hz (Nat.mul_le_mul_right B hl)))
  have hp : a*B*(jointSteps d l B z+1)+a ≤ elementary c n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left (a*B) (Nat.succ_le_succ e)) a).trans (hc n)
  apply le_trans _ (iterate_nat_le (le_F k) hp (n+L))
  rw [iterate_add_apply]
  exact iterate_nat_mono (F_mono k) _ (by simpa using iter_grows (F_ge k) a (n+L))

theorem joint_allowance (u w : ℕ) :
    ∃ a, ∀ L k h Y, 2 ≤ k → 1 ≤ h → L ≤ Y → a ≤ Y →
      let T := (F k)^[a*h] Y
      let V := selectionCost u k h (L+Y)
      Y < T ∧ selectionCost u k h (L+(Y+L)+(Y+L)) ≤ T ∧
      ∃ M, V ≤ M ∧ V*V+V*V ≤ M ∧ childLimit w k M ≤ T := by
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨g,hg⟩ := (e.mul e).add (e.mul e)
  let b := u+g+2
  obtain ⟨a,ha⟩ := ScanTask.allowance_step b w 0
  refine ⟨a+2,?_⟩
  intro L k h Y hk hh hl hy T V
  obtain ⟨hp,he,M,_,_,hs,h₀⟩ := ha L k h Y hk hh hl (by omega)
  have ht : (F k)^[a*h] Y ≤ T := iterate_nat_le (le_F _) (Nat.mul_le_mul_right _ (by omega)) _
  have h₁ : u ≤ b := by unfold b;omega
  have h₂ : elementary w M ≤ (F k)^[a*h] Y :=
    (elementary_mono _ ((Nat.le_add_left ..).trans (Nat.le_add_right ..))).trans h₀
  have hM : M ≤ (F k)^[a*h] Y := (Nat.le_add_right ..).trans ((elementary_ge ..).trans h₂)
  refine ⟨hp.trans_le ht,(selectionCost.mono h₁ le_rfl le_rfl le_rfl).trans (he.trans ht),M,
    (selectionCost.mono h₁ le_rfl le_rfl le_rfl).trans hs,?_,max_le (h₂.trans ht) ?_⟩
  · exact (show V*V+V*V ≤ elementary g V from hg V).trans
      ((selectionCost.compose hk hh le_rfl).trans hs)
  apply (iterate_nat_mono (F_mono k) 2 hM).trans
  rw [← iterate_add_apply]
  apply iterate_nat_le (le_F _)
  rw [Nat.add_mul]
  omega

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
