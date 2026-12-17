import Statements.Literal
import Proofs.Upper.VisitRule.Rank
import Proofs.Upper.Graph.Effects

namespace VASS.Ordinary.Raw.Price

open Journey Chain
variable {d L M B D Q R K N i j m n : ℕ} {G H w u v : List (Arc d)}
    {x y z : Config d} {p : Raw.Price d} {a : Arc d} {f : Row d} {J : Journey d}

def free (p : Raw.Price d) (G : List (Arc d)) := G.filter fun a => p.fee a == 0

theorem mem_free : a ∈ p.free G ↔ a ∈ G ∧ p.fee a = 0 := by simp [free]

theorem free_subset (p : Raw.Price d) (G : List (Arc d)) : p.free G ⊆ G :=
  fun _ h => (mem_free.mp h).1

theorem free_length (p : Raw.Price d) (G : List (Arc d)) : (p.free G).length ≤ G.length :=
  List.length_filter_le ..

theorem free_cost (hw : Walk (p.free G) i w j) : cost p.row w = p.potential j - p.potential i := by
  induction hw with
  | nil => simp
  | cons ha _ ih =>
    have e := (mem_free.mp ha).2
    unfold fee at e
    rw [cost_cons,ih]
    omega

theorem step (p : Raw.Price d) (h : a.Fires x y) : p.level y = p.level x + p.fee a := by
  rw [level,level,fee,h.reading,h.1,h.2.1]
  omega

theorem Proper.mono (h : p.Proper G) (hw : Run G x w y) : p.level x ≤ p.level y := by
  induction hw with
  | nil => exact le_rfl
  | cons ha hf _ ih =>
    apply le_trans _ ih
    rw [p.step hf]
    exact le_add_of_nonneg_right (h.1 _ ha)

theorem Proper.total_eq (h : p.Proper G) (hw : Run G x w y) :
    (p.total x y : ℤ) = p.level y - p.level x :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (h.mono hw))

theorem free_level (hw : Run (p.free G) x w y) : p.level y = p.level x := by
  rw [level,level,hw.cost_eq,free_cost hw.walk]
  omega

open Linear Linear.Ordered Linear.Grouping

theorem Proper.rank (h : p.Proper G) : cycleRank (p.free G) < cycleRank G := by
  obtain ⟨c,hc,he⟩ := h.2
  have ha : Active (cycleSpace G) p.row := by
    refine ⟨liftRow (effect c),Submodule.subset_span ⟨c,hc,rfl⟩,?_⟩
    rw [evaluate_lift]
    exact_mod_cast (show charge p.row (effect c) ≠ 0 from he.ne')
  apply lt_of_le_of_lt _ (dim_lt ha.wall_lt)
  apply dim_le
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨⟨q,hq⟩,_⟩,rfl⟩
  have hm := closed_space (hq.mono (p.free_subset G))
  have hz : charge p.row (effect u) = 0 := by
    change cost p.row u = 0
    rw [free_cost hq,sub_self]
  exact mem_wall.mpr ⟨hm,by rw [evaluate_lift,hz,Int.cast_zero]⟩

end VASS.Ordinary.Raw.Price
