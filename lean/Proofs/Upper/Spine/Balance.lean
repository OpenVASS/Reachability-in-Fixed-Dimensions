import Proofs.Upper.Spine.Size
import Mathlib.Algebra.BigOperators.Fin

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

variable {d l r D S P R W T Q : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {A : Spine d l r} {x y : Stocking d} {n : Fin l → Fin r → ℕ}
    {z : Fin (l+1) → Stocking d}

namespace Spine

variable {m : Fin l × Fin r → ℕ}

def old (D T : ℕ) (n : Fin l → Fin r → ℕ) (a : Fin l × Fin r) := D * (T*n a.1 a.2)

def extra (A : Spine d l r) (D Q : ℕ) (k : Fin l) (i : Fin d) :=
  effect (A.path k) i + (↑(D*Q) : ℤ)*effect (A.tour k) i

def gain (A : Spine d l r) (m : Fin l × Fin r → ℕ) (k : Fin l) (i : Fin d) :=
  ∑ j, A.matrix i (k,j) * (m (k,j) : ℤ)

def error (A : Spine d l r) (D Q T : ℕ) (n : Fin l → Fin r → ℕ)
    (x y : Stocking d) (i : Fin d) :=
  (y i : ℤ) - x i - (∑ k, A.extra D Q k i) - read (A.matrix i) (old D T n)

structure Ideal (A : Spine d l r) (J : Finset (Fin d)) (D T S : ℕ)
    (n : Fin l → Fin r → ℕ) (z : Fin (l+1) → Stocking d) : Prop where
  counts : ∀ k j, 1 ≤ n k j ∧ n k j ≤ S
  positive : ∀ k i, i ∈ J → 1 ≤ z k i
  move : ∀ (k : Fin l) i, A.gain (old D T n) k i =
    (T : ℤ) * z k.succ i - (T : ℤ) * z k.castSucc i

theorem ideal {X Y : Type} [Fintype X] {V : Visits X Empty Y d l r} {h v : X → ℕ}
    (hc : ∀ k j i, V.column k j i = (D : ℤ)*effect (A.cycle k j) i)
    (hi : Inner V h v T S Q n z) : A.Ideal V.active D T S n z := by
  refine ⟨fun k j => ⟨hi.counts k j,?_⟩,hi.margins,fun k i => ?_⟩
  · exact (single_le_sum (f := n k) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      ((single_le_sum (f := fun k => ∑ j, n k j) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans
      ((Nat.le_add_right ..).trans hi.sum))
  · rw [hi.balance, mul_add,add_sub_cancel_left,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [matrix,old,Nat.cast_mul,hc]
    ring

theorem read_eq (A : Spine d l r) (m : Fin l × Fin r → ℕ) (i : Fin d) :
    read (A.matrix i) m = ∑ k, A.gain m k i := by
  simp only [Linear.read,Fintype.sum_prod_type,gain]

theorem telescoping (f : Fin (l+1) → ℤ) :
    (∑ k : Fin l, (f k.succ - f k.castSucc)) = f (Fin.last l) - f 0 := by
  have e := Fin.sum_univ_castSucc f
  rw [Fin.sum_univ_succ] at e
  rw [sum_sub_distrib]
  omega

theorem error_le (hs : Scale P R W S Q T) (ha : A.Valid G J S) (hb : A.Basis D)
    (hi : A.Ideal J D T S n z) (hx : Near T S Q x (z 0))
    (hy : Near T S Q y (z (Fin.last l))) (i : Fin d) :
    (A.error D Q T n x y i).natAbs ≤ Q*S^12 := by
  have h₁ : (∑ k, A.extra D Q k i).natAbs ≤ Q*S^11 :=
    (sum_le (a := 4) ha.count _ (fun k => per_visit hs ha hb k i)).trans
      (hs.q_pow (by decide))
  have h₂ : ((y i : ℤ) - (T : ℤ) * z (Fin.last l) i -
      ((x i : ℤ) - (T : ℤ) * z 0 i)).natAbs ≤ Q*S^11 :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hy i) (hx i)).trans (hs.charge (by decide) Q))
  unfold error
  rw [read_eq]
  simp only [hi.move]
  rw [telescoping (fun k => (T : ℤ) * z k i)]
  have h₃ := hs.charge (show 11 < 12 by decide) Q
  omega

theorem error_eq (A : Spine d l r) (x y : Stocking d) (D Q T : ℕ)
    (n : Fin l → Fin r → ℕ) (i : Fin d) :
    A.error D Q T n x y i = A.target x y i -
      ((↑(D*Q) : ℤ)*∑ k, effect (A.tour k) i) - read (A.matrix i) (old D T n) := by
  simp only [error,target,extra,sum_add_distrib,mul_sum]
  ring

theorem error_space (ha : A.Valid G J S) (hc : A.Compatible D x y) :
    InSpace A.matrix (A.error D Q T n x y) := by
  have hp : InSpace A.matrix (fun i => (↑(D*Q) : ℤ)*∑ k, effect (A.tour k) i) := by
    have he := (columnSpace A.matrix).smul_mem (↑(D*Q) : ℚ)
      ((columnSpace A.matrix).sum_mem (t := Finset.univ)
        (f := fun k i => (effect (A.tour k) i : ℚ)) (fun k _ => ha.span k))
    unfold InSpace
    convert he using 1
    funext i
    simp [sum_apply]
  convert (hc.1.sub hp).sub (InSpace.inventory A.matrix (old D T n)) using 1
  funext i
  exact A.error_eq x y D Q T n i

theorem error_mod (hc : A.Compatible D x y) (i : Fin d) :
    (D : ℤ) ∣ A.error D Q T n x y i := by
  rw [error_eq,Nat.cast_mul]
  apply dvd_sub (dvd_sub (hc.2 i) (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
  apply Finset.dvd_sum
  intro a _
  rw [old,Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

end Spine
end VASS.Ordinary.Raw.Terminal
