import Statements.Axial
import Proofs.Upper.Strip.Wall
import Proofs.Upper.Literal.Free

namespace VASS.Ordinary.Raw.Axis

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d}
    {π : Raw.Price d} {a b x y z f : Row d} {A : Axis d}

def cancel (f a z : Row d) : Row d := fun l => pairing f a*z l - pairing f z*a l

def slice (G : List (Arc d)) (f : Row d) (i : Fin d) :=
  wall (wall (cycleSpace G) f) (Visits.unitRow i)

theorem mem_slice : liftRow z ∈ slice G f i ↔
    liftRow z ∈ cycleSpace G ∧ pairing f z = 0 ∧ z i = 0 := by
  rw [slice,mem_wall,mem_wall,Visits.eval_unit,evaluate_lift,← and_assoc]
  simp only [liftRow,Int.cast_eq_zero]
  rfl

theorem cancel_lift (f a z : Row d) :
    liftRow (cancel f a z) =
      evaluate f (liftRow a) • liftRow z - evaluate f (liftRow z) • liftRow a := by
  rw [evaluate_lift,evaluate_lift]
  funext l
  simp only [cancel,liftRow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul]
  rfl

theorem cancel_wall {T : Space d} (f : Row d)
    (ha : liftRow a ∈ T) (hz : liftRow z ∈ T) : liftRow (cancel f a z) ∈ wall T f := by
  rw [cancel_lift]
  exact scaled_diff f _ _ ha hz

theorem active (hp : π.Proper G) : Active (cycleSpace G) π.row := by
  obtain ⟨c,hc,he⟩ := hp.2
  refine ⟨liftRow (effect c),Submodule.subset_span ⟨c,hc,rfl⟩,?_⟩
  rw [evaluate_lift]
  exact_mod_cast (show Linear.Ordered.charge π.row (effect c) ≠ 0 from he.ne')

theorem dimension_le (hg : cycleRank G ≤ 3) (hp : π.Proper G)
    (hb : liftRow b ∈ wall (cycleSpace G) π.row) (hi : 0 < b i) :
    dimension (slice G π.row i) ≤ 1 := by
  have hx : Active (wall (cycleSpace G) π.row) (Visits.unitRow i) := by
    refine ⟨_,hb,?_⟩
    rw [Visits.eval_unit,liftRow]
    exact_mod_cast hi.ne'
  have := dim_lt (active hp).wall_lt
  have := dim_lt hx.wall_lt
  unfold cycleRank at hg
  unfold slice
  omega

theorem collinear {T : Space d} (hT : dimension T ≤ 1)
    (hx : liftRow x ∈ T) (hy : liftRow y ∈ T) (j l : Fin d) :
    x j*y l = y j*x l := by
  have ht : liftRow (cancel (Visits.unitRow j) x y) ∈ wall T (Visits.unitRow j) :=
    cancel_wall _ hx hy
  by_cases he : Active T (Visits.unitRow j)
  · have he' : ⊥ = wall T (Visits.unitRow j) := by
      apply equal_space bot_le
      have := dim_lt he.wall_lt
      omega
    rw [← he',Submodule.mem_bot] at ht
    rw [cancel_lift,Visits.eval_unit,Visits.eval_unit] at ht
    have hu := congrFun ht l
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftRow,
      Pi.zero_apply,sub_eq_zero] at hu
    exact_mod_cast hu
  · have hz (z : Row d) (h : liftRow z ∈ T) : z j = 0 := by
      by_contra hh
      apply he
      refine ⟨_,h,?_⟩
      rw [Visits.eval_unit,liftRow]
      exact_mod_cast hh
    rw [hz x hx,hz y hy,zero_mul,zero_mul]

end VASS.Ordinary.Raw.Axis
