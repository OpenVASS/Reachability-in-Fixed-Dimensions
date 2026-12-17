import Statements.FixedSetup

/-! The local port data for the linear problem of ST §2. The inputs
survive changes of both the scale and the port. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Finset

variable {d D p q L M B X : ℕ} {G w u v : List (Arc d)} {x y : Config d}
    {J U : Finset (Fin d)} {f : Fin d → ℕ}

def fixedFloor (B L : ℕ) (x : Stocking d) (i : Fin d) := min (x i) ((B+B)*L)

def gainColumn (D : ℕ) (E : End d) (i : Fin d) := (D : ℤ)*effect E.gain i

structure FixedInput (G : List (Arc d)) (J : Finset (Fin d)) (p L B D : ℕ)
    (x : Stocking d) (E : End d) : Prop where
  setup : Prepared G J p B E
  neutral : Access.Neutral D E.access
  size : ∀ i, (gainColumn D E i).natAbs ≤ D*(B*L)
  access : ∀ y : Stocking d, (∀ i ∈ J, fixedFloor B L x i ≤ y i) →
    Legal J (fun i => y i) E.access ∧
    Legal E.small (fun i => (y i : ℤ) + effect E.access i) E.gain

def FixedChoice : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (J : Finset (Fin d)) (x : Config d)
    (w u : List (Arc d)) (L B D : ℕ),
    BoundUpdates G L → OpenEnd G J x w u B D →
    ∀ (U : Finset (Fin d)) (X : ℕ), U ⊆ J → (∀ i ∈ U, x.stock i ≤ X) →
      (∃ f, Blocked G x w U f B X) ∨
      ∃ g, FixedInput G J x.pc L B D x.stock ⟨u,g,U⟩

def FixedUse : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (J : Finset (Fin d)) (p L B D : ℕ)
    (x : Stocking d) (E : End d), 0 < D → FixedInput G J p L B D x E →
    ((∀ i ∉ J, effect E.gain i = 0) → ∀ a : Stock d, Available (J \ E.small) a →
      ∃ r : ℝ, 0 < r ∧ Available J (a + r • liftRow (gainColumn D E))) ∧
    ∀ (S Q T n : ℕ) (y a z : Stocking d), B ≤ S → n ≤ S →
      (∀ i ∈ J, fixedFloor B L x i ≤ y i) → (∀ i ∈ J, i ∉ E.small → 1 ≤ a i) →
      (∀ i, ((y i : ℤ) - (T : ℤ)*a i).natAbs ≤ Q) →
      (∀ i, (z i : ℤ) = a i + (n : ℤ) * gainColumn D E i) →
      FixedEnd G J D S Q T p y z E a n

end VASS.Ordinary.Raw.Terminal
