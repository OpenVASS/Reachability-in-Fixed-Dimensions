import Proofs.Upper.Axial.Choose
import Proofs.Upper.Eliminate.Restore

namespace VASS.Ordinary.Raw.Axis

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d}
    {π : Raw.Price d} {a b x y z f : Row d} {A : Axis d}

def project (f : Row d) (i : Fin d) (a b : Row d) : Axis d where
  scale := (pairing f a * b i).toNat
  stride j := pairing f a * b j
  fee j := b i*a j - b j*a i

theorem expansion (ha : 0 < pairing π.row a) (hb : 0 < b i) (z : Row d) :
    (project π.row i a b).part π i z =
      cancel (Visits.unitRow i) b (cancel π.row a z) := by
  funext j
  rw [show Visits.unitRow i = Eliminate.unit i from rfl]
  simp only [part,project,Int.toNat_of_nonneg (mul_pos ha hb).le,cancel,Eliminate.pair_unit]
  ring

theorem projected (ha : liftRow a ∈ cycleSpace G) (ha' : 0 < pairing π.row a)
    (hb : liftRow b ∈ wall (cycleSpace G) π.row) (hb' : 0 < b i)
    (hz : liftRow z ∈ cycleSpace G) :
    liftRow ((project π.row i a b).part π i z) ∈ slice G π.row i := by
  rw [expansion ha' hb']
  exact cancel_wall _ hb (cancel_wall π.row ha hz)

def factor (L : ℕ) := rawSize L*firstSize L
def adjust (L : ℕ) := firstSize L*(L*L) + firstSize L*(L*L)
def coeff (L : ℕ) := factor L + adjust L
def limit (L : ℕ) := coeff L + (coeff L*(L*L)+coeff L*(L*L)+coeff L*rawSize L)

theorem coefficients (ha : ∀ j, (a j).natAbs ≤ L*L) (he : (pairing f a).natAbs ≤ rawSize L)
    (hb : ∀ j, (b j).natAbs ≤ firstSize L) (i : Fin d) :
    let A := project f i a b
    A.scale ≤ coeff L ∧ (∀ j, (A.stride j).natAbs ≤ coeff L) ∧
      ∀ j, (A.fee j).natAbs ≤ coeff L := by
  have h (j) : (pairing f a*b j).natAbs ≤ coeff L := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul he (hb j)).trans (Nat.le_add_right ..)
  refine ⟨?_,h,?_⟩
  · change (pairing f a*b i).toNat ≤ _
    have := h i
    omega
  · intro j
    refine le_trans ?_ (Nat.le_add_left ..)
    change (b i*a j-b j*a i).natAbs ≤ adjust L
    apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hb _) (ha _)) (Nat.mul_le_mul (hb _) (ha _))

theorem small_part (hA : A.scale ≤ coeff L) (hs : ∀ j, (A.stride j).natAbs ≤ coeff L)
    (hf : ∀ j, (A.fee j).natAbs ≤ coeff L) (hz : ∀ j, (z j).natAbs ≤ L*L)
    (hc : (pairing π.row z).natAbs ≤ rawSize L) (i j : Fin d) :
    (A.part π i z j).natAbs ≤ limit L := by
  refine le_trans ?_ (Nat.le_add_left ..)
  unfold part
  apply (Int.natAbs_sub_le ..).trans
  apply Nat.add_le_add
  · apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul hA (hz _)) (Nat.mul_le_mul (hs _) (hz _))
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hf _) hc

end VASS.Ordinary.Raw.Axis
