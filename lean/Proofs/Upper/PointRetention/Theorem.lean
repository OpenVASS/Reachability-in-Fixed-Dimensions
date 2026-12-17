import Proofs.Upper.PointRetention.Carry

/-! RR §2 on the entire prefix. There is one change to book per
original visit and no dependence on the number of offers. -/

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

theorem retention_words :
    ∃ e, ∀ {d L P a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (cs : List (Visit d P)),
      Scene G A H L → P ≤ L → Visits G A a b cs →
      ∃ ds, Visits G A a b ds ∧ List.Forall₂ (Kept T (price e L)) cs ds := by
  obtain ⟨e,he⟩ := point_retention
  refine ⟨e,?_⟩
  intro d L P a b G A H T cs sc hP hv
  induction hv with
  | nil => exact ⟨[],.nil _,.nil⟩
  | @cons C b cs hC _ ih =>
    obtain ⟨D,hD,hd⟩ := he G A H T C sc hP hC
    obtain ⟨ds,hv,hh⟩ := ih
    rw [hd.first]
    rw [hd.last] at hv
    exact ⟨_,.cons hD hv,.cons hd hh⟩

theorem first_retention : FirstRetention := by
  obtain ⟨e,he⟩ := retention_words
  refine ⟨e,?_⟩
  intro d L P a b G A H T x cs β sc hP hv hpo hp hf K
  obtain ⟨ds,hd,hh⟩ := he G A H T cs sc hP hv
  obtain ⟨t,ht⟩ := Kept.changes hh
  have hm := Kept.improves_word hh
  exact ⟨ds,t,hd,hpo.changes ht,hh,ht,hm.paid hp,hm.rankFloor hf,Kept.physical_word hh⟩

end VASS.Ordinary.Raw.Terminal.Redemption
