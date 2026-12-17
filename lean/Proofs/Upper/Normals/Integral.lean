import Statements.Normals
import Proofs.Upper.Equations.Selection
import Proofs.Upper.Grouping.Report

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

variable {M N E B Q : ℕ} {S : Set (Price d)} {a b : Price d}

theorem active_generator (he : Submodule.span ℝ (liftRow '' S) = H)
    (hf : Active H f) : ∃ a ∈ S, evaluate f (liftRow a) ≠ 0 := by
  by_contra! hn
  apply hf.wall_lt.not_ge
  conv => lhs;rw [← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact mem_wall.mpr ⟨by rw [← he];exact Submodule.subset_span ⟨_,ha,rfl⟩,hn _ ha⟩

theorem charge_bound (hf : PriceBound f N) (ha : PriceBound a M) :
    (charge f a).natAbs ≤ d*(N*M) := by
  have he := sum_abs_le (M := N*M) (fun i => f i * a i) Finset.univ
    (fun i => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hf i) (ha i))
  rwa [Finset.card_univ,Fintype.card_fin] at he

theorem lift_bound {z : ℤ} (h : z.natAbs ≤ M) : |(z : ℝ)| ≤ M := by
  have he : |z| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs];exact_mod_cast h
  exact_mod_cast he

theorem lower_one {z : ℤ} (h : (z : ℝ) ≠ 0) : 1 ≤ |(z : ℝ)| := by
  have hn : 1 ≤ z.natAbs := Int.natAbs_pos.mpr (by exact_mod_cast h)
  have he : 1 ≤ |z| := by rw [← Int.natCast_natAbs];exact_mod_cast hn
  exact_mod_cast he

theorem SmallSpace.hit (hs : SmallSpace H M) (hf : Active H f) :
    ∃ a : Price d, PriceBound a M ∧ liftRow a ∈ H ∧ 1 ≤ |evaluate f (liftRow a)| := by
  obtain ⟨S,hS,he⟩ := hs
  obtain ⟨a,ha,hp⟩ := active_generator he hf
  refine ⟨a,hS a ha,by rw [← he];exact Submodule.subset_span ⟨_,ha,rfl⟩,?_⟩
  rw [evaluate_lift] at hp ⊢
  exact lower_one hp

theorem bounded_value (hf : PriceBound f N) (hx : Within x E) :
    |evaluate f x| ≤ (d*N*E : ℕ) := by
  rw [Nat.cast_mul]
  simpa only [Fintype.card_fin,evaluate] using (abs_price_sum hf (p := x) hx)

end VASS.Linear.Grouping
