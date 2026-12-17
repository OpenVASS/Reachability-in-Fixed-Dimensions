import Proofs.Upper.EditGrid.Select

/-! The loss on the discarded types is less than the slack left by
rounding. In particular, uncharged idle stock retains its exact order. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}

variable [Fintype U]

noncomputable def mass (v : U → Item I J) (m : U → ℝ) (t : ℕ) :=
  ∑ u, if (v u).time = t then m u * (v u).length else 0

theorem mass_on (v : U → Item I J) (m : U → ℝ) (s : Finset ℕ) :
    ∑ t ∈ s, mass v m t = ∑ u, if (v u).time ∈ s then m u * (v u).length else 0 := by
  unfold mass
  rw [sum_comm]
  simp [sum_ite_eq]

variable [Fintype I] [Fintype J]

theorem contribution (hp : p.Box T K) (he : e.Limited D)
    (ht : e.time < h) (hx : 0 ≤ x)
    (hu : e.time ∈ g → 3*e.length/4 ≤ p.value e) :
    (3/4)*(x*e.length) ≤ x*p.value e +
      (1+4*K*D)*(if e.time ∈ range h \ g then x*e.length else 0) := by
  by_cases hg : e.time ∈ g
  · rw [if_neg (by simp [hg]),mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left (hu hg) hx]
  rw [if_pos (mem_sdiff.mpr ⟨mem_range.mpr ht,hg⟩)]
  linarith only [mul_le_mul_of_nonneg_left (hp.low he) hx,mul_nonneg hx he.nonneg]

theorem edit_grid : EditGrid := by
  intro I J U _ _ _ h K D T v m hd htime hv hm ht
  have hM : ∀ t, 0 ≤ mass v m t := by
    intro t
    refine sum_nonneg fun u _ => ?_
    split
    · exact mul_nonneg (hm u) (hv u).nonneg
    · exact le_rfl
  obtain ⟨p,hp,g,_,hg,hl⟩ := subset_grid hd hv ht _ hM
  refine ⟨p,hp,?_⟩
  rw [mass_on,mass_on] at hl
  simp only [mem_range,htime,if_true] at hl
  have e := sum_le_sum (s := univ) (fun u _ =>
    contribution (g := g) hp (hv u) (htime u) (hm u) (hg u))
  rw [← mul_sum,sum_add_distrib,← mul_sum] at e
  have h₀ := sum_nonneg (s := univ) (fun u _ => mul_nonneg (hm u) (hv u).nonneg)
  linarith only [hl,e,h₀]

end VASS.Linear.Edit
