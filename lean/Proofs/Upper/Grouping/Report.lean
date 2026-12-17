import Proofs.Upper.Grouping.Count

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

theorem increasing_of_le (h : ∀ u, f u ≤ g u) (H : Space d) : Increasing H f g := by
  intro x hx
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast h u) (hx.2 u)

theorem report_catalogue {c N : ℕ} {Q : ℝ} {P : Interval d s c} (hp : Report P r N Q)
    (hs : Positive P.space) (hm : ∀ i, Z i ⊆ P.space) (hc : ∀ i, Z i ⊆ C) :
    Catalogue P.space C Z r := by
  refine ⟨hs,hp.active,hm,hc,?_⟩
  cases s with
  | zero => intro i;exact Fin.elim0 i
  | succ s =>
    intro i j hij
    apply increasing_of_le
    intro u
    have h : Monotone (fun k => r k u) := Fin.monotone_iff_le_succ.mpr
      fun k => hp.ordered k.castSucc k.succ rfl u
    exact h hij

end VASS.Linear.Grouping
