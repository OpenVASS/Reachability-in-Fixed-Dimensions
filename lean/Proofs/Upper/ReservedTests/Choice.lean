import Statements.ReservedTests
import Proofs.Upper.SplitShare.Theorem

/-! The chosen windows can be combined before the height and
site allowances of the next call have been fixed. -/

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
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

namespace Choice

theorem relax (hp : Z.Choice G A V T x a b m c j μ R₀ k n) (hk : k ≤ f₀)
    (hl : ∀ v, μ v ≤ ν v) (hn : ∀ v, n*μ v ≤ g₀*ν v) :
    Z.Choice G A V T x a b m c j ν R₀ f₀ g₀ := by
  intro s t z hw
  obtain ⟨i,l,h₁,h₂⟩ := hp s t z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) s).trans hw)
  exact ⟨i,l,h₁,h₂.relax le_rfl (hn _) (hl _) le_rfl⟩

theorem append (h₁ : (Z.part α).Choice G A V T x a i p c j μ R₀ k n)
    (h₂ : (Z.part β).Choice G A V T (x+p.sum) l b q c j μ R₀ k' n')
    (hM : Monotone μ) (hR : Monotone R₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hi : i ≤ l) :
    (Z.part (α+β)).Choice G A V T x a b (p++q) c j μ R₀ (k+k') (n+n') := by
  intro X Y z hw
  rw [Nat.add_assoc] at hw
  obtain ⟨u,v,⟨hu,hv,hw'⟩,hl⟩ := h₁ X Y (k'+z) hw
  obtain ⟨s,t,⟨hs,ht,hw''⟩,hr⟩ := h₂ u v z hw'
  have h := hM (hR hs)
  refine ⟨s,t,⟨hu.trans hs,ht.trans hv,hw''⟩,?_⟩
  rw [Nat.add_mul]
  exact (hl.relax le_rfl (Nat.mul_le_mul_left _ h) h (hR ht)).append hr hα hβ hi

theorem finish (hp : ∀ R₀ : ℕ → ℕ, Monotone R₀ →
    Z.Choice G A V T x a b m c (j-1) μ R₀ k n)
    (hj : 2 ≤ j) (hk : k ≤ X) (hn : n ≤ X)
    (hm : ∀ v, μ v ≤ selectionCost c j 1 (X+v)) :
    Z.Plan G A V T x a b m c j X X h := by
  apply Plan.step hj
  intro R₀ s t z hR hw
  obtain ⟨i,l,h₁,h₂⟩ := hp R₀ hR s t z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) s).trans hw)
  exact ⟨i,l,h₁,h₂.relax le_rfl (Nat.mul_le_mul hn (hm _)) (hm _) le_rfl⟩

theorem widen (hs : (Z.part α).Choice G A V T x a b p c j μ R₀ k n)
    (hz : Z.Ready G A V T x a b p B) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    Z.Choice G A V T x a b p c j μ R₀ k n := by
  intro s t z hw
  obtain ⟨i,l,h₁,h₂⟩ := hs s t z hw
  exact ⟨i,l,h₁,h₂.widen hz hα hα'⟩

end Choice

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
