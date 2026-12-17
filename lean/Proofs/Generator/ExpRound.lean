import Proofs.Generator.Exponential

namespace VASS.Gen.Exp

open Action

/-- Transferring t back to m has the same exact choice as exchanging
their names. It is harmless for either transfer to stop early. -/
def round (r : ℕ) (l : Digits) := (group r l).star ;;ₐ (flow unwind).star

theorem round_code : SCode round := group_code.star.seq (BCode.flow unwind).star.stage

variable {l : Digits} {R v : ℚ}

theorem round_safe (hl : l ≠ []) (hr : R = rate l - v) (hv : 0 ≤ v) (hg : v ≤ gap l)
    (n : ℕ) : Safe (round (n+1) l) (prices R v (n+1) (n+1)) (prices R v n n) := by
  refine Safe.seq ((group_safe hl hr hv hg n).star.weaken ?_ ?_)
    (unwind_safe (A := prices R v n n) rfl)
  · intro a ha
    exact Prices.mono (P := prices R v (n+1) (n+1)) (Q := prices R v (n+1) n)
      le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left (f_inc _) hv) _) le_rfl ha
  · intro a ha
    exact Prices.mono (P := prices R v (n+1) n) (Q := prices R v n n)
      (add_le_add_right (mul_le_mul_of_nonneg_left (f_inc _) hv) _) le_rfl le_rfl ha

def amount (l : Digits) (r : ℕ) : Bank :=
  first.eff (q l) (p l) + (r:ℚ) • more.eff (q l) (p l)

theorem amount_eq (hl : l ≠ []) (hr : R = rate l - v) (n : ℕ) :
    (prices R v (n+1) n).slack (amount l (n+1)) = 0 := by
  unfold amount
  rw [← Tariff.mul,earnings n hr]
  have h : (2*f (n+1)-1/2)*(q l + (↑(n+1:ℕ):ℚ)*q l) -
      f n * ((↑(n+1:ℕ):ℚ)*q l) = 0 := by
    linear_combination q l * group_eq n
  rw [h,rate_mul hl]
  have h' : rate l * ((↑(n+1:ℕ):ℚ)*q l) = (↑(n+1:ℕ):ℚ)*p l := by
    rw [mul_left_comm,rate_mul hl]
  rw [h'];ring

theorem round_full (hl : l ≠ []) (hr : R = rate l - v) (hr' : 0 ≤ R) (hv : 0 ≤ v)
    (n : ℕ) {a : Bank} (ha : Balanced (prices R v (n+1) (n+1)) a)
    (hm : 0 < a.m) (ht : a.t = 0) :
    ∃ b : Bank, Bulk (round (n+1) l) a b ∧ Balanced (prices R v n n) b ∧
      0 < b.m ∧ b.t = 0 := by
  have ha' : Balanced (prices R v (n+1) n) a :=
    ha.change (by simp [Prices.due,prices,ht])
  have hq := q_pos hl
  have em : (amount l (n+1)).m < 0 := by
    simp only [amount,Bank.m_add,Bank.m_mul]
    simp only [first,more,Tariff.eff,Bank.m,Nat.cast_succ]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) hq.le]
  have et : 0 < (amount l (n+1)).t := by
    simp only [amount,Bank.t_add,Bank.t_mul]
    simp [first,more,Tariff.eff,Bank.t]
    positivity
  have ep : 0 ≤ (amount l (n+1)).park := by
    simp only [amount,Bank.park_add,Bank.park_mul]
    simp only [first,more,Tariff.eff,Bank.park]
    positivity
  obtain ⟨b,e,hb,hb₁,hb₂,_⟩ :=
    (group_full hl (n+1)).exhaust_m (good hr' hv _ _) ha' (amount_eq hl hr n) em et.le ep
  have hb' : Balanced (prices R v n n) b :=
    hb.change (by simp [Prices.due,prices,hb₁])
  have hbt : 0 < b.t := by
    change b.t = a.t + a.m / -(amount l (n+1)).m * (amount l (n+1)).t at hb₂
    rw [hb₂,ht,zero_add]
    exact mul_pos (div_pos hm (neg_pos.mpr em)) et
  have eu : (prices R v n n).slack unwind = 0 := by
    simp [unwind,Prices.slack,prices,Prices.due,Bank.amt,Bank.m,Bank.t,Bank.park]
    ring
  obtain ⟨c,g,hc,hc₁,hc₂,_⟩ := (Full.flow unwind).exhaust_t (good hr' hv _ _) hb' eu
    zero_le_one (by change (-1:ℚ) < 0; norm_num) le_rfl
  refine ⟨_,e.seq g,hc,?_,hc₁⟩
  change c.m = b.m + b.t / (-(-1:ℚ)) * 1 at hc₂
  simpa [hc₂,hb₁] using hbt

theorem end_full (hl : l ≠ []) (hr : R = rate l - v) (hr' : 0 ≤ R) (hv : 0 ≤ v)
    {a : Bank} (ha : Balanced (prices R v 0 0) a) (hm : 0 < a.m) (ht : a.t = 0) :
    ∃ b : Bank, Bulk (endTrees l) a b ∧ Balanced (.flat R) b ∧
      b.m = 0 ∧ b.t = 0 ∧ 0 < b.park := by
  have hq := q_pos hl
  have eq : (prices R v 0 0).slack (last.eff (q l) (p l)) = 0 := by
    rw [hr]
    simp only [Prices.slack,Prices.due,prices,f_zero,last,Tariff.eff,
      Bank.m,Bank.t,Bank.park,Bank.amt]
    linarith [rate_mul hl]
  obtain ⟨b,e,hb,hm',ht',hp'⟩ := (tree_ord _ _).full.exhaust_m (good hr' hv _ _)
    ha eq (by change -1*q l < 0;linarith) (by change 0 ≤ 0*q l;simp)
    (by change 0 ≤ (15/16)*q l;positivity)
  have he : b.t = 0 := by simpa [Bank.t,Tariff.eff,last,ht] using ht'
  refine ⟨b,e,hb.change ?_,hm',he,?_⟩
  · simp [Prices.due,prices,Prices.flat,hm',he]
  · change b.park = a.park + a.m / (-(-1*q l)) * (15/16*q l) at hp'
    rw [hp']
    have h := ha.1.2.2.1
    simp only [neg_mul,one_mul,neg_neg]
    positivity

/-- The factor retained at the exact final price. -/
def discount (l : Digits) (h z : ℕ) := half (h+1) * g (G z) * gap l

theorem discount_bounds (hl : l ≠ []) (h z : ℕ) :
    0 ≤ discount l h z ∧ discount l h z ≤ gap l := by
  have h₁ := half_pos (h+1)
  have h₂ := zero_lt_one.trans_le (g_ge (G z))
  have h₃ := gap_pos hl
  unfold discount
  exact ⟨by positivity,mul_le_of_le_one_left h₃.le (factor_small (Nat.succ_pos _) _)⟩

theorem exit_price (l : Digits) (h z : ℕ) : price l h (G z) = rate l - discount l h z := by
  rw [discount,half_succ,price];ring

theorem enter_price (l : Digits) (h z : ℕ) :
    price l (h+1) z = price l h (G z) + discount l h z * f z := by
  rw [exit_price,price,discount]
  linear_combination half (h+1) * gap l * identity z

theorem enter_le (hl : l ≠ []) (h z : ℕ) {r : ℕ} (hr : r ≤ z) (a : Bank) (ha : a.OK) :
    (Prices.flat (price l (h+1) z)).slack a ≤
      (prices (price l h (G z)) (discount l h z) r r).slack a := by
  have hv := (discount_bounds hl h z).1
  have hb := mul_le_mul_of_nonneg_left (f_mono hr) hv
  have hc := mul_nonneg hv (f_nn z)
  rw [enter_price]
  refine Prices.mono ?_ ?_ ?_ ha <;> simp only [prices,Prices.flat] <;> linarith

theorem exit_le (hl : l ≠ []) (h z : ℕ) {z' : ℕ} (hz : z' ≤ G z) :
    price l h z' ≤ price l h (G z) := by
  unfold price
  have he := mul_le_mul_of_nonneg_left (g_anti hz) (half_pos h).le
  linarith [mul_le_mul_of_nonneg_right he (gap_pos hl).le]

end VASS.Gen.Exp
