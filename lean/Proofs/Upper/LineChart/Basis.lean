import Statements.LineChart
import Proofs.Upper.Axial.Theorem

namespace VASS.Ordinary.Raw.Chart

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {J : Journey d}
    {π : Raw.Price d} {x y z f : Row d} {A : Axis d} {C : Chart d}
    {a b s t : ℤ}

def oriented (z : Row d) (j : Fin d) : Row d := fun l => z j*z l

theorem oriented_lift (z : Row d) (j : Fin d) :
    liftRow (oriented z j) = (z j : ℝ) • liftRow z := by
  ext
  simp [oriented,liftRow]

theorem orient (h : A.Valid G π i B) (hs : A.Support G π i j) :
    ∃ y : Row d, liftRow y ∈ Axis.slice G π.row i ∧ 0 < y j ∧
      (∀ l, (y l).natAbs ≤ B*B) ∧ ∀ x, liftRow x ∈ cycleSpace G →
        ∀ l, y j * A.part π i x l = y l * A.part π i x j := by
  obtain ⟨c,hc,hz⟩ := hs
  let z := A.part π i (effect c)
  have he : liftRow (effect c) ∈ cycleSpace G := Submodule.subset_span ⟨c,hc,rfl⟩
  have hm : liftRow z ∈ Axis.slice G π.row i := Axis.mem_slice.mpr (h.along _ he)
  refine ⟨oriented z j,?_,by rw [oriented,← sq];exact sq_pos_of_ne_zero hz,?_,?_⟩
  · rw [oriented_lift]
    exact Submodule.smul_mem _ _ hm
  · intro l
    rw [oriented,Int.natAbs_mul]
    exact Nat.mul_le_mul (h.simple _ hc j) (h.simple _ hc l)
  · intro x hx l
    have e : z j * A.part π i x l = A.part π i x j * z l := h.parallel _ _ he hx _ _
    rw [mul_comm _ (z l)] at e
    unfold oriented
    rw [mul_assoc,e,mul_assoc]

def fromRow (A : Axis d) (j : Fin d) (y : Row d) : Chart d where
  direction l := (A.scale : ℤ)*y l
  stride l := A.stride l*y j - A.stride j*y l
  fee l := A.fee l*y j - A.fee j*y l

theorem equation (h : y j * A.part π i x l = y l * A.part π i x j) :
    (fromRow A j y).direction j * x l =
      (fromRow A j y).direction l * x j + (fromRow A j y).stride l * x i +
        (fromRow A j y).fee l * pairing π.row x := by
  simp only [fromRow]
  unfold Axis.part at h
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr h using 1
  ring

end VASS.Ordinary.Raw.Chart
