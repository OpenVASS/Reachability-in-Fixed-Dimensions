import Proofs.Upper.RankSelection.Plan

/-! A choice on a scale is valid on every subinterval. Its current
test count k and the coefficient n of the later allowance are
independent. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

def Choice (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (m : List (Stock d)) (c j : ℕ) (μ R : ℕ → ℕ) (k n : ℕ) :=
  ∀ p q z, p + Scan.width d (k+z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      Plan G A T x a b m c j (n*μ (R i)) (μ (R i)) (R l)

namespace Choice

theorem relax (hp : Choice G A T x a b m c j μ R k n) (hk : k ≤ f)
    (hl : ∀ v, μ v ≤ ν v) (hn : ∀ v, n*μ v ≤ g*ν v) :
    Choice G A T x a b m c j ν R f g := by
  intro p q z hw
  obtain ⟨i,l,h₁,h₂⟩ := hp p q z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) p).trans hw)
  exact ⟨i,l,h₁,h₂.relax le_rfl (hn _) (hl _) le_rfl⟩

theorem append (hM : Monotone μ) (hR : Monotone R)
    (h₁ : Choice G A T x a i m₁ c j μ R k n)
    (h₂ : Choice G A T (x+m₁.sum) l b m₂ c j μ R p q) (hi : i ≤ l) :
    Choice G A T x a b (m₁++m₂) c j μ R (k+p) (n+q) := by
  intro X Y z hw
  rw [Nat.add_assoc] at hw
  obtain ⟨u,v,⟨hu,hv,hw'⟩,hl⟩ := h₁ X Y (p+z) hw
  obtain ⟨s,t,⟨hs,ht,hw''⟩,hr⟩ := h₂ u v z hw'
  have h := hM (hR hs)
  refine ⟨s,t,⟨hu.trans hs,ht.trans hv,hw''⟩,?_⟩
  rw [Nat.add_mul]
  exact (hl.relax le_rfl (Nat.mul_le_mul_left _ h) h (hR ht)).append hr hi

theorem finish (hp : ∀ R : ℕ → ℕ, Monotone R → Choice G A T x a b m c (j-1) μ R k n)
    (hj : 2 ≤ j) (hk : k ≤ X) (hn : n ≤ X)
    (hm : ∀ v, μ v ≤ selectionCost c j 1 (X+v)) :
    Plan G A T x a b m c j X X h := by
  apply Plan.step hj
  intro R p q z hR hw
  obtain ⟨i,l,h₁,h₂⟩ := hp R hR p q z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) p).trans hw)
  exact ⟨i,l,h₁,h₂.relax le_rfl (Nat.mul_le_mul hn (hm _)) (hm _) le_rfl⟩

theorem immediate (hp : Selects G A T x a b m μ R k 1) (hj : 1 ≤ j)
    (hm : ∀ v, 1 ≤ μ v) : Choice G A T x a b m c j μ R k 1 := by
  intro p q z hw
  obtain ⟨i,l,h₁,h₂⟩ := hp p q z hw
  rw [one_mul] at h₂
  refine ⟨i,l,h₁,?_⟩
  rw [one_mul]
  exact Plan.single h₂ hj (hm _)

end Choice

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
