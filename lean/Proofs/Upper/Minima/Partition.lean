import Proofs.Upper.Minima.Weights
import Proofs.Upper.GuardMap.Rank

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}

structure Partition (G : List (Arc d)) (g : Fin d → Fin d) (h : Fin d → ℕ) : Prop where
  fixed : ∀ i, g (g i) = g i
  agree : ∀ i j, g i = g j → ∀ w, SimpleCycle G w →
    (h i : ℤ)*effect w i = (h j : ℤ)*effect w j
  exact : ∀ i j, (∀ w, SimpleCycle G w →
    (h i : ℤ)*effect w i = (h j : ℤ)*effect w j) → g i = g j

theorem choose_partition (hc : Catalogue G C) (h : Fin d → ℕ) :
    ∃ g, Partition G g h := by
  classical
  let v (i : Fin d) (u : Fin k) := (h i : ℤ)*effect (C u) i
  let rep := fun t : Set.range v => Classical.choose t.property
  let g := fun i => rep ⟨v i,i,rfl⟩
  have hv (i) : v (g i) = v i := Classical.choose_spec (show v i ∈ Set.range v from ⟨i,rfl⟩)
  have he (i j) (hij : v i = v j) : g i = g j := congrArg rep (Subtype.ext hij)
  refine ⟨g,fun i => he _ _ (hv i),?_,?_⟩
  · intro i j hij w hw
    obtain ⟨z,rfl⟩ := hc.covers _ hw
    have : v i = v j := by rw [← hv i,hij,hv]
    exact congrFun this z
  · intro i j hij
    exact he _ _ (funext fun z => hij _ (hc.simple z))

theorem abs_le {j i : Fin d} {a b : ℕ}
    (hij : ∀ z, (a : ℤ)*((weights C i : ℤ)*effect (C z) i) =
      (b : ℤ)*((weights C j : ℤ)*effect (C z) j))
    (hi : ∃ z, effect (C z) i ≠ 0) : a ≤ b := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨t,ht⟩ := hit hz
  have he := congrArg Int.natAbs (hij t)
  rw [Int.natAbs_mul,Int.natAbs_natCast,ht,Int.natAbs_mul (b : ℤ),Int.natAbs_natCast] at he
  exact Nat.le_of_mul_le_mul_right (he.le.trans (Nat.mul_le_mul_left _ (limit C j t))) (max_pos C)

theorem nonzero (hf : f.Sound G) (hc : Catalogue G C)
    (hi : ∃ w, SimpleCycle (G.map f.edge) w ∧ effect w i ≠ 0) :
    f.index i = i ∧ ∃ z, effect (C z) i ≠ 0 := by
  obtain ⟨w,hw,he⟩ := hi
  obtain ⟨u,hu,rfl⟩ := pull_cycle hw
  obtain ⟨p,hp⟩ := hu.1
  have hh : f.index i = i := Classical.byContradiction fun h => he (inactive hf hp h)
  obtain ⟨z,rfl⟩ := hc.covers _ hu
  refine ⟨hh,z,fun hz => he ?_⟩
  have h₁ := closed hf hp i
  rwa [hh,hz,mul_zero] at h₁

end VASS.Ordinary.Raw.Minimum
