import Proofs.Upper.IntegralPrice.Price

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}

theorem integral_price : IntegralPrice := by
  intro d I J K O P iK iI iJ iO iP S t A U b θ E M D R m e h hb hm hd
  let T := max (gain t m e) 0 + b * size e
  have ht : 0 ≤ T := add_nonneg (le_max_right _ _) (mul_nonneg h.floor (Nat.cast_nonneg _))
  have he : Held S t b T E D m e := h.begin hm fun a =>
    (Nat.le_mul_of_pos_left _ (reference_pos S.coeff E e)).trans (hd a)
  obtain ⟨n,y,hn,_,hy,hs,_,hp,hr⟩ :=
    deletion_run S t A U b θ T E M D R m e h ht he hd
  have hf := fits_words (Q:=queries t) fun a => (hy.safe a).valid
  have hz := final_price h hb hn hf hs hr hp
  rw [potential] at hz
  simp only [priceWeight,targetWeight,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat] at hz ⊢
  exact Terminal.original (Nat.cast_nonneg _) (Nat.one_le_cast.mpr h.precision)
    hb h.rate (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hz

end VASS.Ordinary.Travel.Pricing.Shorten
