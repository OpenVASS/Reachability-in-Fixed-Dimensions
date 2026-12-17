import Statements.Comparison
import Proofs.Upper.Eliminate.Restore
import Proofs.Upper.Literal.Potentials

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {j : Fin d} {a b m n M D E : ℕ} {π : Price d}

namespace Comparison

def row (i j : Fin d) (a b : ℕ) : Row d :=
  fun l => (a : ℤ) * Eliminate.unit i l - (b : ℤ) * Eliminate.unit j l

theorem pair (i j : Fin d) (a b : ℕ) (v : Row d) :
    pairing (row i j a b) v = (a : ℤ)*v i - (b : ℤ)*v j := by
  simp only [pairing,row,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  change (a : ℤ)*pairing (Eliminate.unit i) v - (b : ℤ)*pairing (Eliminate.unit j) v = _
  rw [Eliminate.pair_unit,Eliminate.pair_unit]

theorem read (i j : Fin d) (a b : ℕ) (x : Stocking d) :
    Linear.read (row i j a b) x = (a : ℤ)*x i - (b : ℤ)*x j :=
  pair i j a b (fun l => (x l : ℤ))

theorem bound (i j : Fin d) (ha : a ≤ L*L) (hb : b ≤ L*L) (l : Fin d) :
    (row i j a b l).natAbs ≤ L*L+L*L := by
  apply (Int.natAbs_sub_le ..).trans
  apply Nat.add_le_add
  · simp only [Eliminate.unit]
    split <;> simp [ha]
  · simp only [Eliminate.unit]
    split <;> simp [hb]

theorem edge (hv : BoundUpdates G L) (ha : a ≤ L*L) (hb : b ≤ L*L)
    (i j : Fin d) (e : Arc d) (he : e ∈ G) :
    (pairing (row i j a b) e.change).natAbs ≤ (L*L)*L+(L*L)*L := by
  rw [pair]
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul ha (hv _ he _)) (Nat.mul_le_mul hb (hv _ he _))

end Comparison
end VASS.Ordinary.Raw
