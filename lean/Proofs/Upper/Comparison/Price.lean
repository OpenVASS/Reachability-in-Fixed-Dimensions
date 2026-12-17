import Proofs.Upper.Comparison.Rows
import Proofs.Upper.Comparison.Slope

/-! The price is proper by separation of rows. The potential
corrects for individual edges with negative raw cost. -/

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {j : Fin d} {a b m n M D E : ℕ} {π : Price d}

open Comparison

theorem comparison_rule : ComparisonRule := by
  intro d G L i j hl hv hs hij hi hj hd
  obtain ⟨a,b,ha,hb,ha',hb',h⟩ := tighten hl hv hj hd
  have hc : CycleNonnegative G (row i j a b) := by
    intro c he
    rw [cost,pair]
    exact sub_nonneg.mpr (h _ he)
  have he : ∃ c, SimpleCycle G c ∧ 0 < cost (row i j a b) c := by
    by_contra! hn
    obtain ⟨u,hu,he⟩ := hi.1
    refine hij (hs i j ⟨_,hu,he.ne'⟩ ⟨a,b,ha,hb,?_⟩)
    intro c hc'
    have h₀ := le_antisymm (hn _ hc') (hc _ hc')
    rw [cost,pair,sub_eq_zero] at h₀
    exact h₀
  obtain ⟨π,heq,hp,hm⟩ := Price.potentials G _ _ hc (edge hv ha' hb' i j)
  refine ⟨π,⟨hp,by rw [heq];exact he⟩,⟨?_,?_⟩,fun q => (hm q).2,
    a,b,ha,hb,fun x => ?_⟩
  · rw [heq]
    exact fun l => (bound i j ha' hb' l).trans (Nat.le_add_right ..)
  · intro q
    obtain ⟨h₁,h₂⟩ := hm q
    have := Nat.mul_le_mul_right (L*L*L+L*L*L) hl
    unfold compareBound
    omega
  · rw [heq,Comparison.read]

end VASS.Ordinary.Raw
