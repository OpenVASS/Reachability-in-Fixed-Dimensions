import Statements.ReturnBits
import Proofs.Upper.Gap.Estimates

namespace VASS.Ordinary.Travel.ReturnBits

open Raw.Chain

variable {d L V M E i j a b k B Z H : ℕ}

def Size (H a i : ℕ) := i ≤ 2^(H*a)

theorem Size.inc (ha : Size H a i) (h : a ≤ b) : Size H b i :=
  Nat.le_trans ha (Gap.exp_mono (Nat.mul_le_mul_left H h))

theorem Size.lift (ha : Size H a i) (h : H ≤ k) : Size k a i :=
  Nat.le_trans ha (Gap.exp_mono (Nat.mul_le_mul_right a h))

theorem Size.mul (ha : Size H a i) (hb : Size H b j) : Size H (a+b) (i*j) := by
  unfold Size
  rw [mul_add,pow_add]
  exact Nat.mul_le_mul ha hb

theorem Size.add (ha : Size H a i) (hb : Size H b j) (hh : 1 ≤ H) :
    Size H (a+b+1) (i+j) := by
  have h : 2^(H*(a+b)) + 2^(H*(a+b)) ≤ 2^(H*(a+b+1)) := by
    rw [← mul_two,← pow_succ,Nat.mul_succ]
    exact Gap.exp_mono (by omega)
  exact (Nat.add_le_add (ha.inc (Nat.le_add_right a b))
    (hb.inc (Nat.le_add_left b a))).trans h

theorem Size.pow (ha : Size H a i) (n : ℕ) : Size H (a*n) (i^n) := by
  unfold Size
  rw [← mul_assoc,pow_mul]
  exact Nat.pow_le_pow_left ha _

theorem Size.one (h : i ≤ 2^H) : Size H 1 i := by simpa [Size] using h

def store (d : ℕ) := 1+4*d
def depth (d : ℕ) := (store d+9)*((d+3)^(d+1)+1)
def factor (d : ℕ) := depth d+4

structure Data (L V M H : ℕ) : Prop where
  large : 1 ≤ H
  three : Size H 1 3
  length : Size H 1 L
  bound : Size H 1 V
  base : Size H 1 M

theorem Data.one (_h : Data L V M H) : Size H 1 1 :=
  Size.one (Nat.pow_pos (by decide))

theorem Data.two (h : Data L V M H) : Size H 1 2 :=
  Size.one ((Gap.exp_mono h.large : 2^1 ≤ 2^H))

theorem Data.store_bound (h : Data L V M H) (hi : Size H 1 i) (d : ℕ) :
    Size H (store d) (storedSize d L i) :=
  h.length.mul ((((h.two.mul hi).add h.one h.large)).pow d)

theorem Data.depth_bound (h : Data L V M H) (hi : Size H 1 i) (d : ℕ) :
    Size H (depth d) (shortSize d (storedSize d L i) V (M+1)) := by
  have hh := (((h.two.mul (h.store_bound hi d)).add h.bound h.large).add
    (h.base.add h.one h.large) h.large).add h.three h.large
  exact (hh.inc (b := store d+9) (by omega)).pow _

theorem Data.step (h : Data L V M H) (hi : Size H 1 i) (d : ℕ) :
    Size H (factor d) (i+shortSize d (storedSize d L i) V (M+1)+1) :=
  (((hi.add (h.depth_bound hi d) h.large).add h.one h.large)).inc
    (by unfold factor;omega)

theorem Data.larger (h : Data L V M H) (hh : H ≤ k) : Data L V M k :=
  ⟨h.large.trans hh,h.three.lift hh,h.length.lift hh,h.bound.lift hh,h.base.lift hh⟩

theorem Data.ladder_bound (h : Data L V M H) (d k : ℕ) :
    Size H ((factor d)^k) (ladder d L V M k) := by
  induction k with
  | zero => simpa [ladder] using h.base
  | succ k ih =>
    have ht := h.larger (show H ≤ H*(factor d)^k from
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold factor;omega)))
    have hh := ht.step (Size.one ih) d
    unfold Size at *
    rw [ladder,pow_succ,← mul_assoc]
    exact hh

end VASS.Ordinary.Travel.ReturnBits
