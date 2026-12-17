import Proofs.Generator.Matching

/-! Common divisibility and exact matching. The physical denominator
D was fixed when printing. Only the number of initial repetitions can
still be chosen by the run. -/

namespace VASS.Gen

open Action

def held (D C : ℕ) : Bank := ((C:ℚ)/D,0,0,0)

def ratio (n z D : ℕ) (b : Bank) : ℚ :=
  (D:ℚ)*b.scale/((base n z:ℚ)*((nu n:ℚ)+1))

theorem ratio_pos {n z D : ℕ} (hD : 0 < D) {b : Bank} (hb : Tight (blank n ++ [0]) 0 z b) :
    0 < ratio n z D b := by
  have hb' := hb.2
  have he : 0 < base n z := Nat.mul_pos (nu_pos _) (Nat.succ_pos _)
  unfold ratio;positivity

theorem match_eq {n z D k c : ℕ} (hD : 0 < D) {b : Bank}
    (hb : Tight (blank n ++ [0]) 0 z b) (ht : b.t = 0) (hp : b.park = 0)
    (e : (k:ℚ)*ratio n z D b = c) :
    held D (nu n*c) = Dilation k b + (↑(budget n z*c:ℕ):ℚ) • remove n D := by
  have hbase : 0 < base n z := Nat.mul_pos (nu_pos _) (Nat.succ_pos _)
  have he : (k:ℚ)*D*b.scale = (base n z:ℚ)*((nu n:ℚ)+1)*c := by
    unfold ratio at e
    rw [← mul_div_assoc,div_eq_iff (by positivity)] at e
    linarith
  have hf : (k:ℚ)*D*b.amt = (budget n z:ℚ)*((nu n:ℚ)+1)*c := by
    apply mul_left_cancel₀ (show (base n z:ℚ) ≠ 0 by positivity)
    have h := need_eq hb
    linear_combination (budget n z:ℚ)*he - ((k:ℚ)*D)*h
  have hg : (k:ℚ)*D*b.m = (nu n:ℚ)*c + (budget n z:ℚ)*c*nu n := by
    rw [Bank.scale,ht,hp,add_zero,add_zero] at he
    rw [he,base,budget]
    push_cast
    ring
  apply Bank.ext
  all_goals
    simp only [Dilation,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add,
      Bank.m_mul,Bank.t_mul,Bank.park_mul,Bank.amt_mul,ht,hp]
  · change (↑(nu n*c:ℕ):ℚ)/D = k*b.m + (↑(budget n z*c:ℕ):ℚ)*(-((nu n:ℚ)/D))
    push_cast
    field_simp
    linarith
  · simp [held,remove,Bank.t]
  · simp [held,remove,Bank.park]
  · change 0 = k*b.amt + (↑(budget n z*c:ℕ):ℚ)*(-((↑(nu n+1:ℕ):ℚ)/D))
    push_cast
    field_simp
    linarith

def supply (n D a : ℕ) := prefixGen n a ;;ₐ matching n D

theorem supply_code {X : Type} {V : (X → ℕ) → Prop} (n : ℕ)
    {a : X → ℕ} (ha : Arithmetic V a) :
    ∃ D : ℕ, 0 < D ∧ Writes V (coreRead n D) (fun i => supply n D (a i)) :=
  ((prefix_code n ha).mono fun _ hD h => h.seq (matching_code hD n)).pick

theorem supply_sound {n D a : ℕ} (hD : 0 < D) {u : Core} (h : supply n D a (zeroCore n) u)
    (hd : u.2.1 = blank n) (hb : u.2.2.amt = 0)
    {C : ℕ} (hc : (D:ℚ)*u.2.2.scale = C) :
    2*budget n (argument u.1)*C ≤ u.1.1 := by
  obtain ⟨x,e,g⟩ := h
  exact matching_sound hD g (prefix_sound e) hd hb hc

theorem supply_full {D : ℕ} (hD : 0 < D) (n a m : ℕ) :
    ∃ C : ℕ, m ≤ C ∧ supply n D a (zeroCore n)
      ((2*budget n (output n a)*C,output n a,0),blank n,held D C) := by
  obtain ⟨b,hb,ht,hp,h⟩ := prefix_full n a
  obtain ⟨k,c,hk,hm,he⟩ := integral_large h (ratio_pos hD hb) m
  have hg := match_eq hD hb ht hp he
  refine ⟨nu n*c,hm.trans (Nat.le_mul_of_pos_left _ (nu_pos _)),_,hk,?_⟩
  rw [show 2*budget n (output n a)*(nu n*c) = 2*nu n*(budget n (output n a)*c) by ring]
  exact matching_full (scaled_ok k hb.1.1)
    ⟨by change 0 ≤ (↑(nu n*c:ℕ):ℚ)/D;positivity,le_rfl,le_rfl,le_rfl⟩ hg

end VASS.Gen
