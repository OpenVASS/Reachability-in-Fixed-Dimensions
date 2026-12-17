import Statements.Correction
import Proofs.Upper.Geometry.Mixed
import Proofs.Upper.VisitRule.Rank

/-! A common annihilating row either controls an individual
counter or gives a hyperplane with strictly positive stock
on every physical coordinate. -/

namespace VASS.Ordinary.OddPrice

open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ} {G : List (Arc d)} {f : Row d}

private theorem controlled_of_nonnegative {i : Fin d} (hi : f i ≠ 0)
    (h : ∀ j, 0 ≤ f j) (hz : ∀ p w, Walk G p w p → cost f w = 0) :
    Controlled G i := by
  let w : Fin d → ℕ := fun j => (f j).toNat
  have hpos : 0 < w i := by
    have hfi := h i
    dsimp only [w]
    omega
  have he : signed false w = f := by
    funext j
    simp [signed, w, Int.toNat_of_nonneg (h j)]
  refine ⟨false, w, hpos, ?_⟩
  rw [he]
  intro u hu
  obtain ⟨p, hp⟩ := hu.1
  exact (hz p u hp).ge

private theorem controlled_of_nonpositive {i : Fin d} (hi : f i ≠ 0)
    (h : ∀ j, f j ≤ 0) (hz : ∀ p w, Walk G p w p → cost f w = 0) :
    Controlled G i := by
  let w : Fin d → ℕ := fun j => (-f j).toNat
  have hpos : 0 < w i := by
    have hfi := h i
    dsimp only [w]
    omega
  have he : signed true w = f := by
    funext j
    simp [signed, w, Int.toNat_of_nonneg (neg_nonneg.mpr (h j))]
  refine ⟨true, w, hpos, ?_⟩
  rw [he]
  intro u hu
  obtain ⟨p, hp⟩ := hu.1
  exact (hz p u hp).ge

private theorem full_wall_of_mixed (h : Mixed (⊤ : Space d) f) :
    ∃ z ∈ wall (⊤ : Space d) f, Available Finset.univ z := by
  let x : Stock d := fun _ => 1
  have hx : x ∈ (⊤ : Space d) := Submodule.mem_top
  have ha : Available Finset.univ x := ⟨fun _ => zero_le_one, fun _ _ => zero_lt_one⟩
  rcases lt_trichotomy (evaluate f x) 0 with he | he | he
  · obtain ⟨y, hy, hp⟩ := h.2
    exact opposite ha hx hy f ⟨-evaluate f x / evaluate f y, div_pos (neg_pos.mpr he) hp,
      by rw [div_mul_cancel₀ _ hp.ne', add_neg_cancel]⟩
  · exact ⟨x, mem_wall.mpr ⟨hx, he⟩, ha⟩
  · obtain ⟨y, hy, hn⟩ := h.1
    exact opposite ha hx hy f ⟨-evaluate f x / evaluate f y,
      div_pos_of_neg_of_neg (neg_neg_of_pos he) hn,
      by rw [div_mul_cancel₀ _ hn.ne, add_neg_cancel]⟩

theorem plane_or_controlled (h : Hyperplane G) :
    (∃ i, Controlled G i) ∨
      ∃ H : Space d, cycleSpace G ≤ H ∧ dimension H + 1 = d ∧
        ∃ z ∈ H, Available Finset.univ z := by
  obtain ⟨f, ⟨k, hk⟩, hz⟩ := h
  by_cases hpos : ∀ j, 0 ≤ f j
  · exact .inl ⟨k, controlled_of_nonnegative hk hpos hz⟩
  by_cases hneg : ∀ j, f j ≤ 0
  · exact .inl ⟨k, controlled_of_nonpositive hk hneg hz⟩
  obtain ⟨i, hi⟩ := not_forall.mp hpos
  obtain ⟨j, hj⟩ := not_forall.mp hneg
  let coord (t : Fin d) : Stock d := fun l => if l = t then 1 else 0
  have hcone (t : Fin d) : coord t ∈ cone (⊤ : Space d) := by
    refine ⟨Submodule.mem_top, fun l => ?_⟩
    simp only [coord]
    split <;> positivity
  have hread (t : Fin d) : evaluate f (coord t) = (f t : ℝ) := by
    simp [evaluate, coord, mul_ite]
  have hmix : Mixed (⊤ : Space d) f := by
    refine ⟨⟨coord i, hcone i, ?_⟩, ⟨coord j, hcone j, ?_⟩⟩
    · rw [hread]
      exact_mod_cast lt_of_not_ge hi
    · rw [hread]
      exact_mod_cast lt_of_not_ge hj
  have hdim : dimension (⊤ : Space d) = d := by simp [dimension, Stock]
  refine .inr ⟨wall (⊤ : Space d) f, ?_, hmix.active.dimension_eq.trans hdim,
    full_wall_of_mixed hmix⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨p, hp⟩ := hu.1
  refine mem_wall.mpr ⟨Submodule.mem_top, ?_⟩
  rw [evaluate_lift]
  exact_mod_cast hz p u hp

end VASS.Ordinary.OddPrice
