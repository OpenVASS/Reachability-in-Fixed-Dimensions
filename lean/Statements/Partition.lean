import Statements.Family

/-! Coefficient conditions for the ordered exterior cut in OP. -/

namespace VASS.Linear.Ordered.Family

variable {I X J T : Type} {U : I → Type} {d : ℕ} {s c : I → ℕ}
    (F : Family I X J T U d s c)

def OnSide (p : X → Bool) (b : Bool) (a : X → ℤ) :=
  ∀ x, p x ≠ b → a x = 0

def Local (p : X → Bool) (a : X → ℤ) := OnSide p true a ∨ OnSide p false a

def Whole (p : X → Bool) (b : Bool) (j : I) :=
  (∀ k, OnSide p b ((F.part j).left k)) ∧
  (∀ k, OnSide p b ((F.part j).right k)) ∧
  ∀ t, OnSide p b ((F.part j).O t)

/-- Only the level equations may cross the cut. On the retained half
their coefficients must be those of the level on the left port. -/
def Partitioned :=
  ∀ i, ∃ p : X → Bool,
    (∀ t, Local p (F.mark t)) ∧ (∀ t, Local p ((F.part i).O t)) ∧
    (∀ k, OnSide p true ((F.part i).left k)) ∧
    (∀ k, OnSide p false ((F.part i).right k)) ∧
    (∀ j, (F.level i j = 0 ∧ Local p (F.L j)) ∨
      ∀ x, p x = true → F.L j x = ∑ k, F.level i j k * (F.part i).left k x) ∧
    ∀ j, j ≠ i → F.Whole p true j ∨ F.Whole p false j

def CutFromPartition : Prop :=
  ∀ {I X J T : Type} {U : I → Type} [Fintype X] {d : ℕ} {s c : I → ℕ}
    (F : Family I X J T U d s c) (w : X → ℝ) (R : ℝ),
    F.Partitioned → 0 ≤ R → (∀ x, 0 ≤ w x) → (∀ j, |evaluate (F.L j) w| ≤ R) →
    F.Separate w R

end VASS.Linear.Ordered.Family
