import Statements.VisitPreparation
import Proofs.Upper.FreeOptimization.Theorem

/-! A low interval may straddle visit boundaries. Intersect it
with both lists and use the same full-rank subset throughout. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}

theorem first_roof (h : Roof T x (p ++ q) α) : Roof T x p α :=
  fun _ hu => h _ (List.prefix_append_of_prefix hu)

theorem last_roof (h : Roof T x (p ++ q) α) : Roof T (x+p.sum) q α := by
  intro u hu
  have hv := h _ ((List.prefix_append_right_inj p).mpr hu)
  rwa [List.sum_append, ← add_assoc] at hv

theorem Economical.weaken (h : Economical V T x p α K) (ha : 0 ≤ α) (hk : K ≤ U) :
    Economical V T x p α U := by
  intro R hr he u m v hu W hw hh
  exact (h R hr he u m v hu W hw hh).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (ha.trans hw))

theorem Economical.append (h : Economical V T x p α K)
    (g : Economical V T (x+p.sum) q α U) (ha : 0 ≤ α) :
    Economical V T x (p++q) α (K+U) := by
  intro R hr he u m v hu W hw hh
  rw [List.append_assoc] at hu
  rcases List.append_eq_append_iff.mp hu with ⟨t,rfl,ht⟩|⟨t,rfl,ht⟩
  · rw [List.sum_append,← add_assoc] at hh
    exact g.weaken ha (Nat.le_add_left _ _) R hr he t m v
      (ht.trans (List.append_assoc ..).symm) W hw hh
  rcases List.append_eq_append_iff.mp ht with ⟨w,rfl,rfl⟩|⟨w,rfl,rfl⟩
  · exact h.weaken ha (Nat.le_add_right _ _) R hr he u m w
      (List.append_assoc ..).symm W hw hh
  have h₁ := h R hr he u t [] (by simp) W hw (first_roof hh)
  have h₂ := g R hr he [] w v (by simp) W hw (by
    simpa only [List.sum_nil,add_zero,List.sum_append,← add_assoc] using last_roof hh)
  rw [travel_append,Nat.cast_add,add_mul]
  exact add_le_add h₁ h₂

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
