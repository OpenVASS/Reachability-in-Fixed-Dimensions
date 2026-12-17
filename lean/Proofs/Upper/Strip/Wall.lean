import Statements.Strip
import Proofs.Upper.Scheme.Theorem

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

open Linear Linear.Grouping Linear.Ordered

theorem live_iff : Live G i ↔ ¬Silent G i := by
  unfold Live Silent
  push Not
  rfl

theorem Live.active (hi : Live G i) : Active (cycleSpace G) (Visits.unitRow i) := by
  obtain ⟨c,hc,hne⟩ := hi
  refine ⟨liftRow (effect c),Submodule.subset_span ⟨c,hc,rfl⟩,?_⟩
  rw [Visits.eval_unit,liftRow]
  exact_mod_cast hne

def ker (G : List (Arc d)) (i : Fin d) := wall (cycleSpace G) (Visits.unitRow i)

theorem mem_ker {z : Stock d} : z ∈ ker G i ↔ z ∈ cycleSpace G ∧ z i = 0 := by
  rw [ker,mem_wall,Visits.eval_unit]

theorem parallel_iff : Parallel G i j ↔ ker G i ≤ ker G j := by
  exact ⟨fun h _ hz => mem_ker.mpr ⟨(mem_ker.mp hz).1,
    h _ (mem_ker.mp hz).1 (mem_ker.mp hz).2⟩,
    fun h _ hz he => (mem_ker.mp (h (mem_ker.mpr ⟨hz,he⟩))).2⟩

theorem Parallel.refl (G : List (Arc d)) (i : Fin d) : Parallel G i i :=
  fun _ _ h => h

theorem Parallel.trans (h : Parallel G i j) (g : Parallel G j l) : Parallel G i l :=
  fun z hz he => g z hz (h z hz he)

theorem Parallel.flip (h : Parallel G i j) (hi : Live G i) (hj : Live G j) :
    Parallel G j i := by
  have he : dimension (ker G j) ≤ dimension (ker G i) := by
    unfold ker
    have := hi.active.dimension_eq
    have := hj.active.dimension_eq
    omega
  exact parallel_iff.mpr (equal_space (parallel_iff.mp h) he).ge

theorem separate (hg : cycleRank G ≤ 2) (hi : Active (cycleSpace G) (Visits.unitRow i))
    (hp : ¬Parallel G i j) {a b : Stock d} (ha : a ∈ cycleSpace G) (hb : b ∈ cycleSpace G)
    (h₁ : a i = b i) (h₂ : a j = b j) : a = b := by
  have hj : Active (ker G i) (Visits.unitRow j) := by
    unfold Parallel at hp
    push Not at hp
    obtain ⟨z,hz,hi,hj⟩ := hp
    exact ⟨z,mem_ker.mpr ⟨hz,hi⟩,by rw [Visits.eval_unit];exact hj⟩
  have he : ⊥ = wall (ker G i) (Visits.unitRow j) := by
    apply equal_space bot_le
    have h₃ : dimension (ker G i) < cycleRank G := dim_lt hi.wall_lt
    have := dim_lt hj.wall_lt
    omega
  suffices hm : a - b ∈ wall (ker G i) (Visits.unitRow j) by
    rwa [← he,Submodule.mem_bot,sub_eq_zero] at hm
  exact mem_wall.mpr ⟨mem_ker.mpr ⟨(cycleSpace G).sub_mem ha hb,
    by rw [Pi.sub_apply,h₁,sub_self]⟩,by rw [Visits.eval_unit,Pi.sub_apply,h₂,sub_self]⟩

end VASS.Ordinary.Raw.Plane
