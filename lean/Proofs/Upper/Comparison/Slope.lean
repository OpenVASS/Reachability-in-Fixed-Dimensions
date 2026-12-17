import Statements.Comparison
import Proofs.Upper.Abundance.Theorem

/-! Tighten the comparison to the smallest ratio on simple cycles
increasing the second coordinate. On cycles with nonpositive second
effect the new inequality only gets weaker. -/

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {j : Fin d} {a b m n M D E : ℕ} {π : Price d}

namespace Comparison

theorem nonpositive {r s x y : ℤ} (ha : 0 < a)
    (hs : 0 < s) (hy : y ≤ 0)
    (h₁ : (b : ℤ) * s ≤ (a : ℤ) * r) (h₂ : (b : ℤ) * y ≤ (a : ℤ) * x) :
    r*y ≤ s*x := by
  have hp : (0 : ℤ) < a := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ hp
  calc
    (a : ℤ)*(r*y) = ((a : ℤ)*r)*y := by ring
    _ ≤ ((b : ℤ)*s)*y := mul_le_mul_of_nonpos_right h₁ hy
    _ = s*((b : ℤ)*y) := by ring
    _ ≤ s*((a : ℤ)*x) := mul_le_mul_of_nonneg_left h₂ hs.le
    _ = (a : ℤ)*(s*x) := by ring

theorem tighten (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hj : BothSigns G j) (hd : Dominates G i j) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ L*L ∧ b ≤ L*L ∧
      ∀ c, SimpleCycle G c → (b : ℤ)*effect c j ≤ (a : ℤ)*effect c i := by
  obtain ⟨a,b,ha,hb,h⟩ := hd
  obtain ⟨k,C,hC,_⟩ := list_cycles G hl
  let S := Finset.univ.filter fun z => 0 < effect (C z) j
  have hs : S.Nonempty := by
    obtain ⟨c,hc,he⟩ := hj.1
    obtain ⟨z,rfl⟩ := hC.covers _ hc
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  obtain ⟨z,hz,hmin⟩ := S.exists_min_image
    (fun t => (effect (C t) i : ℚ)/(effect (C t) j : ℚ)) hs
  have h₁ := (Finset.mem_filter.mp hz).2
  have h₂ : 0 < effect (C z) i := by
    have h₀ : (0 : ℤ) < b := by exact_mod_cast hb
    have he := (mul_pos h₀ h₁).trans_le (h _ (hC.simple z))
    exact pos_of_mul_pos_right he (Int.natCast_nonneg _)
  have bound (l : Fin d) : (effect (C z) l).toNat ≤ L*L := by
    obtain ⟨_,hw⟩ := (hC.simple z).1
    have := (effect_bound hw.subset l L (fun _ he => hv _ he l)).trans
      (Nat.mul_le_mul_right _ ((hC.simple z).length_le.trans hl))
    omega
  refine ⟨(effect (C z) j).toNat,(effect (C z) i).toNat,by omega,by omega,bound _,bound _,?_⟩
  intro c hc
  rw [Int.toNat_of_nonneg h₁.le,Int.toNat_of_nonneg h₂.le]
  rcases le_or_gt (effect c j) 0 with hn | hp
  · exact nonpositive ha h₁ hn (h _ (hC.simple z)) (h _ hc)
  obtain ⟨t,rfl⟩ := hC.covers _ hc
  have he := hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  have hq := (div_le_div_iff₀ (by exact_mod_cast h₁ : (0 : ℚ) < effect (C z) j)
    (by exact_mod_cast hp : (0 : ℚ) < effect (C t) j)).mp he
  rw [mul_comm (effect (C z) j)]
  exact_mod_cast hq

end Comparison
end VASS.Ordinary.Raw
