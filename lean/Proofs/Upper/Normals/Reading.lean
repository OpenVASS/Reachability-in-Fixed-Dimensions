import Proofs.Upper.Normals.Select

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

variable {M N E B Q : ℕ} {S : Set (Price d)} {a b : Price d}

theorem Aligned.sign (h : Aligned H f g) (hx : x ∈ H) (hp : 0 ≤ evaluate g x) :
    0 ≤ evaluate f x := by
  obtain ⟨t,ht,he⟩ := h
  rw [he x hx] at hp
  exact nonneg_of_mul_nonneg_right hp ht

theorem Aligned.compare (h : Aligned H f g) (hs : SmallSpace H M)
    (hf : Active H f) (hb : PriceBound f N) (hx : x ∈ H) :
    |evaluate f x| ≤ (d*(N*M) : ℕ)*|evaluate g x| := by
  obtain ⟨a,ha,hm,he⟩ := hs.hit (h.symm.active hf)
  obtain ⟨t,_,h⟩ := h
  have hc : |evaluate f (liftRow a)| ≤ (d*(N*M) : ℕ) := by
    rw [evaluate_lift];exact lift_bound (charge_bound hb ha)
  calc
    _ ≤ |evaluate g (liftRow a)| * |evaluate f x| :=
      le_mul_of_one_le_left (abs_nonneg _) he
    _ = |evaluate f (liftRow a)| * |evaluate g x| := by
      rw [h _ hm,h x hx,abs_mul,abs_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem common_reading : CommonReading := by
  intro d H f u M N E B hs hu ha hn hb
  refine ⟨fun _ hv => ha.sign hv,?_⟩
  rintro x ⟨r,hr,hx⟩ hp
  have hv : Within r E := hr
  have hgap : |evaluate f (liftMark x - r)| ≤ ((B+d*B*E : ℕ) : ℝ) := by
    rw [evaluate_sub,price_mark,Nat.cast_add]
    exact (abs_sub ..).trans (add_le_add (lift_bound hp) (bounded_value hb hv))
  have hcomp := (ha.compare hs hu hn hx).trans
    (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _))
  have hsum := (abs_add_le _ _).trans (add_le_add (bounded_value hn hv) hcomp)
  rw [evaluate_sub,add_sub_cancel,price_mark,← Nat.cast_mul,← Nat.cast_add] at hsum
  exact Ordinary.abs_to_nat hsum

end VASS.Linear.Grouping
