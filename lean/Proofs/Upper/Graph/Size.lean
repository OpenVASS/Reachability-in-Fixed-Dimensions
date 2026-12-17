import Statements.StoredInstance
import Proofs.Upper.Graph.Address
import Proofs.Upper.SearchWork
import Proofs.Complexity.Bounds

/-! The exact-product alphabet and binary size are controlled even
when the price row has large coefficients. -/

namespace VASS.Ordinary.Store

variable {d B : ℕ} {r : ℤ} {f : Row d}

theorem pack_size (p : ℕ) (h : r.natAbs ≤ B) :
    (pack B p r).size ≤ p.size + (B.size+1) := by
  rw [Nat.size_le,pow_add,pow_succ,Nat.mul_comm]
  have he : width B ≤ 2^B.size * 2 := by
    have := Nat.lt_size_self B
    unfold width
    omega
  calc
    pack B p r < width B*(p+1) := by
      rw [pack,Nat.mul_succ]
      exact Nat.add_lt_add_left (digit_lt h) _
    _ ≤ _ := Nat.mul_le_mul he (Nat.lt_size_self p)

theorem lift_size {x : Config d} (h : (Linear.read f x.stock).natAbs ≤ B) :
    (liftConfig f B x).size ≤ x.size + (B.size+1) := by
  simp only [Config.size,liftConfig]
  have := pack_size x.pc h
  omega

theorem edges_size (a : Arc d) :
    ((edges f B a).map Arc.size).sum ≤ width B * (a.size + 2*(B.size+1)) := by
  have hl : (edges f B a).length ≤ width B :=
    (List.length_filterMap_le _ _).trans List.length_range.le
  apply le_trans _ (Nat.mul_le_mul_right _ hl)
  apply list_budget
  intro b hb
  obtain ⟨r,hr,he,rfl⟩ := edges_iff.mp hb
  have h₁ := pack_size a.src hr
  have h₂ := pack_size a.dst he
  simp only [Arc.size,liftArc]
  omega

theorem graph_size (G : List (Arc d)) :
    ((product G f B).map Arc.size).sum ≤
      width B*((G.map Arc.size).sum + 2*G.length*(B.size+1)) := by
  induction G with
  | nil => simp [product]
  | cons a G ih =>
    have h := Nat.add_le_add (edges_size (f := f) (B := B) a) ih
    rw [product,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,List.length_cons]
    exact le_trans h (le_of_eq (by ring))

theorem instance_size (A : Instance d) (hx : (Linear.read f A.source.stock).natAbs ≤ B)
    (hy : (Linear.read f A.target.stock).natAbs ≤ B) :
    (liftInstance A f B).size ≤ width B * (A.size + 2*(A.graph.length+1)*(B.size+1)) := by
  have h₁ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_mul_of_pos_left d (positive B)) (length_bound A.graph f B))
    ((lift_size hx).trans (Nat.le_mul_of_pos_left _ (positive B))))
    ((lift_size hy).trans (Nat.le_mul_of_pos_left _ (positive B)))
  apply le_trans (Nat.add_le_add h₁ (graph_size (f := f) (B := B) A.graph))
  unfold Instance.size
  exact le_of_eq (by ring)

end VASS.Ordinary.Store
