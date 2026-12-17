import Proofs.Upper.EditPrices.Dated
import Mathlib.Tactic.FieldSimp

/-! WA (E.4). The precision is chosen once using the price coefficient.
Absorbing the length error leaves a constant independent of word sizes. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}

theorem absorb {S P W V N : ℝ} (hn : 1 ≤ C) (hp : 0 ≤ P) (hb : P ≤ C)
    (hs : 0 ≤ S) (hw : W ≤ V) (hv : 0 ≤ V) (hz : 0 ≤ N) (hc : 0 ≤ c)
    (h : S ≤ P * (S / ((2*C:ℕ):ℝ) + W + (n:ℝ)*c + N)) :
    S ≤ coeff n C * (V+N+c) := by
  have hpos : 0 < (C : ℝ) := by positivity
  have he : S ≤ C * (S / (2*C) + V + (n:ℝ)*c + N) := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add le_rfl hw) le_rfl) le_rfl) hp).trans
      (mul_le_mul_of_nonneg_right hb (by positivity)))
  have eq : (C:ℝ) * (S / (2*C)) = S/2 := by field_simp
  simp only [mul_add] at he
  rw [eq] at he
  simp only [coeff,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [he,show 0 ≤ (C:ℝ)*n*V by positivity,show 0 ≤ (C:ℝ)*n*N by positivity,
    mul_nonneg hpos.le hc]

theorem edit_prices : EditPrices := by
  intro d I J U _ _ _ h k L M C T G p z hh hplan hg hp ho hr x hx c hc hy
  obtain ⟨hn,m,_,_,_,hb,hs⟩ := hplan
  let a := Fintype.card I + Fintype.card J
  let A := Data.initial k a L C (2*C) M
  have hr' : Rounds d (Fintype.card (I ⊕ J)) (Fintype.card Empty) m
      (Common.rounds A.width) A := by
    rw [Fintype.card_sum,Fintype.card_empty]
    exact hs (2*C) (by omega) M
  have h₁ := (dates hh hg hp hx hr).observed hr' (capped_account p z hc hy)
    (balance hg p z x) (fun i hi t _ => constant G p z x i hi t)
  rw [cost hg,length hg,observed hg] at h₁
  have e : (∑ _i ∈ univ \ common I J, c) = Fintype.card I * c := by
    rw [other,sum_image Sum.inl_injective.injOn,sum_const,card_univ,nsmul_eq_mul]
  rw [e] at h₁
  have hj := hr'.take (Nat.le_add_right (Joint.rounds A.width) (A.width+1))
  have hpos : 0 ≤ Common.bound m A.width := pow_nonneg (Joint.limits hj).pos.le _
  apply absorb hn hpos hb _ (stock_cost hg hp ho z hx) _ _ hc h₁
  · refine sum_nonneg fun u _ => mul_nonneg (hx u) ?_
    rw [items,(hg u).length]
    exact Nat.cast_nonneg _
  · exact sum_nonneg fun i _ => sum_nonneg fun t _ => abs_nonneg _
  exact sum_nonneg fun j _ => abs_nonneg _

end Edits

end VASS.Ordinary.Travel.Pricing
