import Statements.LowGroups
import Mathlib.Data.List.Perm.Subperm

/-! The residual estimate (D.3) in WA. A return keeps the full reference
offset after deletions, including when no group is left. -/

namespace VASS.Ordinary.Travel.Pricing

open Matrix

variable {d : ℕ} {I J : Type}

noncomputable def value [Fintype I] (A : I → Arc d → ℤ) (p : I → ℝ) (σ : ℝ)
    (m : ℕ) (w : List (Arc d)) := p ⬝ᵥ readings A w + m * σ

noncomputable def reserve [Fintype I] (A : I → Arc d → ℤ) (p : I → ℝ) (σ b : ℝ)
    (m : ℕ) (w : List (Arc d)) := value A p σ m w + b * w.length

def TestFloor [Fintype I] (Q : Query d J) (A : I → Arc d → ℤ) (p : I → ℝ)
    (σ b : ℝ) (R : ℕ) := ∀ m, 1 ≤ m → m ≤ R → ∀ w,
      Q.substitute m w → 0 ≤ reserve A p σ b m w

def testPower (d L H T r n : ℕ) :=
  let k := buffer d L H T r
  (k+1 + k*r)*n

def Residual : Prop :=
  ∀ {d : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (Q : Query d J) (A : I → Arc d → ℤ) (p : I → ℝ)
    (σ b : ℝ) (R L H r m q : ℕ) (w : List (Arc d)) (bs zs : List (List (Arc d))),
    TestFloor Q A p σ b R → 1 ≤ m → Q.substitute m w → Grouped Q w L H bs →
    1 ≤ q → zs ⊆ bs → zs.flatten.Subperm (copies w q) →
    testPower d L H (q*w.length) r (q*m) ≤ R →
    0 ≤ (r:ℝ) * reserve A p σ b (q*m) zs.flatten + 2 * q * reserve A p σ b m w

end VASS.Ordinary.Travel.Pricing
