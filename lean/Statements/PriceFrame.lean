import Statements.TreeExtension

/-! WA C.2. Each term space is described twice. Its generators
test compatibility of prices. Its equations measure deviation
from the space and serve as private rows for shortening. Both
descriptions occupy at most the ambient dimension in rows. -/

namespace VASS.Linear

open Matrix Finset

variable {I : Type} {B n M : ℕ} {v s : I → ℤ} {g f : I → I → ℤ}
  {x y h : I → ℝ} {P : (I → ℤ) → Prop} {r : ℝ}

def liftVec (v : I → ℤ) (i : I) : ℝ := v i

structure Frame (I : Type) where
  gen : I → I → ℤ
  eqs : I → I → ℤ

def frameSize (n B : ℕ) := B + box (2*n) n B

variable [Fintype I]

def Frame.contains (F : Frame I) (v : I → ℤ) := ∀ i, dot (F.eqs i) v = 0

def Frame.annihilates (F : Frame I) (h : I → ℝ) := ∀ i, evaluate (F.gen i) h = 0

def Frame.smaller (F G : Frame I) := ∀ i, G.contains (F.gen i)

noncomputable def Frame.error (F : Frame I) (x : I → ℝ) := ∑ i, |evaluate (F.eqs i) x|

structure Frame.Valid (F : Frame I) (B : ℕ) : Prop where
  generators : Fits B F.gen
  equations : Fits B F.eqs
  member : ∀ i, F.contains (F.gen i)
  dual : ∀ h, F.annihilates h →
    ∃ y, ∀ i, evaluate (fun j => F.eqs j i) y = h i

def PriceFrame : Prop :=
  ∀ {I : Type} [Fintype I] (B : ℕ) (P : (I → ℤ) → Prop),
    P 0 → (∀ v, P v → ∀ i, (v i).natAbs ≤ B) →
    ∃ F : Frame I, F.Valid (frameSize (Fintype.card I) B) ∧
      (∀ i, P (F.gen i)) ∧ (∀ v, P v → F.contains v)

def FrameBound : Prop :=
  ∀ {I : Type} [Fintype I] (n B : ℕ) (F : Frame I) (h x : I → ℝ) (r : ℝ),
    Fintype.card I ≤ n → F.Valid B → F.annihilates h → 0 ≤ r → (∀ i, |h i| ≤ r) →
    |h ⬝ᵥ x| ≤ Tree.treeCost n 1 B * r * F.error x

end VASS.Linear
