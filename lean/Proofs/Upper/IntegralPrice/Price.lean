import Proofs.Upper.IntegralPrice.Terminal

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}

variable [Fintype K] [Fintype I] [Fintype J] [Fintype O] [Fintype P]

theorem final_price (h : Rules S t A U b θ E M D R) (hb : b ≤ θ)
    (hn : 1 ≤ n) (hf : fits (queries t) (words y))
    (hs : E * size y ≤ E * S.coeff * target A y + n * size e)
    (hr : -(n*T) ≤ E * (gain t (references n m) y + b * size y))
    (hp : potential t A U S.coeff θ (references n m) y ≤ n * potential t A U S.coeff θ m e) :
    0 ≤ E * potential t A U S.coeff θ m e + T + θ*((S.coeff:ℝ)+1)*size e := by
  have hu : localSize U (words y) ≤ S.coeff * size y := h.static.localRows.localSize_le hf
  have hstop : -(n * (T + θ*((S.coeff:ℝ)+1)*size e)) ≤
      E * potential t A U S.coeff θ (references n m) y := by
    simp only [potential,targetWeight,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact Terminal.stop (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb h.rate (Nat.cast_nonneg _)
      (by exact_mod_cast hs) (by exact_mod_cast hu) hr
  exact Terminal.cancel (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn) hstop hp

theorem reference_pos (C E : ℕ) (e : K → Holding d) : 1 ≤ repeatBound C E e :=
  Nat.pow_pos (Nat.succ_pos _)

theorem Rules.begin (h : Rules S t A U b θ E M D R) (hm : ∀ a, 1 ≤ m a)
    (hd : ∀ a, m a ≤ D) :
    let e := beginAt t m S.input M
    Held S t b (max (gain t m e) 0 + b * size e) E D m e :=
  ⟨fun a => ⟨hm a, hd a⟩,fun a => Holding.Covered.start (h.ready a) (h.small a) _,
    add_le_add (le_max_left _ _) le_rfl⟩

end VASS.Ordinary.Travel.Pricing.Shorten
