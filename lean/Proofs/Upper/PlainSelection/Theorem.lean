import Proofs.Upper.PlainSelection.Inheritance

/-! Solve the ordinary word first at each level. Its answer is
available as an immediate call inside the reserved splitting rule.
Both use inherited rules only at the strictly preceding level. -/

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

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

theorem joint_induction : JointInduction := by
  intro h hrn
  obtain ⟨s,hs⟩ := long_step h
  obtain ⟨g,hg⟩ := into_reserved s hrn
  obtain ⟨e₀,b₀,hbase⟩ := base
  obtain ⟨e₁,hplain⟩ := inheritance s
  obtain ⟨e₂,hres⟩ := Reservation.inheritance g
  let e := e₀+e₁+e₂
  obtain ⟨u,a₁,hu⟩ := hs e
  obtain ⟨f,a₂,hf⟩ := hg e u
  obtain ⟨b₁,hb₁⟩ := hplain e u
  obtain ⟨b₂,hb₂⟩ := hres e f
  let c := b₀+b₁+b₂+a₁+a₂
  have word (r : ℕ) (hr : 3 ≤ r) (ih : Joint e c (r-1)) : LongAt After r c u s :=
    hu r c hr (by unfold c;omega) ih
  have reserved (r : ℕ) (hr : 3 ≤ r) (ih : Joint e c (r-1)) : Reservation.LongAt r c f g :=
    hf r c hr (by unfold c;omega) ih (word r hr ih)
  have hi : ∀ j, 2 ≤ j → Joint e c j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact hbase e c (by unfold e;omega) (by unfold c;omega)
    | succ j hj ih =>
      have hr : 3 ≤ j+1 := by omega
      exact ⟨hb₁ _ _ hr (by unfold e;omega) (by unfold c;omega) ih.1 (word _ hr ih),
        hb₂ _ _ hr (by unfold e;omega) (by unfold c;omega) ih.2 (reserved _ hr ih)⟩
  exact ⟨c,f,g,fun r hr => reserved r hr (hi _ (by omega))⟩

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

open Raw.Terminal.Redemption

theorem even_from_joint : EvenFromJoint :=
  fun h₁ h₂ => even_from_reserved (Plain.joint_induction h₁ h₂)

end VASS.Ordinary
