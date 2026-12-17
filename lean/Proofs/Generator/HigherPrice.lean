import Proofs.Generator.Conversion

/-!
Section 7. A context consists of n untouched pairs, one pair to be
increased and the suffix x :: l starting at the just decreased digit.
Thus j = n+3 and d = n+2 in (23). All fractions below are rational.
-/

namespace VASS.Gen.Higher

def sigma (κ : ℕ) : ℚ := 1 / (((κ:ℚ)+3)*κ)

structure Context where
  n : ℕ
  κ : ℕ
  z : ℕ
  x : ℕ
  l : Digits
  large : 8*(n+3) ≤ κ

namespace Context

variable (c : Context)

def s := c.x :: c.l
def old := (c.x+1) :: c.l
def d : ℚ := c.n + 2
def N : ℚ := c.z + (c.κ:ℚ) + 1
def Q := q c.s
def A := q c.l
def P := p c.s
def B := p c.l
def J := rate c.s
def qu := c.d*c.Q + c.A
def pu := c.d*c.P + c.B
def qv := c.N*c.Q - c.A
def δ := 1/(c.Q*c.qu)
def ε := 1/(c.Q*c.qv)
def π₀ := c.J + theta c.z*c.δ
def V := c.J - c.ε
def prices : Prices := ⟨c.π₀,c.J,c.V⟩

theorem k_large : 8*(c.d+1) ≤ (c.κ:ℚ) := by
  unfold d
  rw [show (c.n:ℚ)+2+1 = c.n+3 by ring]
  exact_mod_cast c.large

theorem k_ge : (8:ℚ) ≤ c.κ := by
  have he := c.k_large
  unfold d at he
  linarith [Nat.cast_nonneg (α := ℚ) c.n]

theorem d_ge : 2 ≤ c.d := by unfold d;linarith [Nat.cast_nonneg (α := ℚ) c.n]
theorem N_ge : 2 ≤ c.N := by unfold N;linarith [c.k_ge,Nat.cast_nonneg (α := ℚ) c.z]

theorem Q_pos : 0 < c.Q := q_cons_pos _ _
theorem A_nn : 0 ≤ c.A := q_nn _
theorem A_lt : c.A < c.Q := q_grow _ _
theorem qu_ge : 3*c.A ≤ c.qu := by
  unfold qu
  linarith [c.A_lt,mul_le_mul_of_nonneg_right c.d_ge c.Q_pos.le]

theorem qu_le : c.qu ≤ (c.d+1)*c.Q := by unfold qu;linarith [c.A_lt]
theorem Q_le : c.Q ≤ c.qu := by
  unfold qu
  linarith [c.A_nn,c.Q_pos,mul_le_mul_of_nonneg_right c.d_ge c.Q_pos.le]

theorem qu_pos : 0 < c.qu := c.Q_pos.trans_le c.Q_le
theorem qv_ge : (c.z+(c.κ:ℚ))*c.Q ≤ c.qv := by unfold qv N;linarith [c.A_lt]
theorem qv_half : c.N*c.Q ≤ 2*c.qv := by
  unfold qv
  linarith [c.A_lt,mul_le_mul_of_nonneg_right c.N_ge c.Q_pos.le]

theorem separation : 4*c.qu ≤ c.qv := by
  refine le_trans ?_ c.qv_ge
  linarith [c.qu_le,c.Q_pos,c.qu_pos,mul_le_mul_of_nonneg_right c.k_large c.Q_pos.le,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) c.z) c.Q_pos.le]

theorem qv_pos : 0 < c.qv := by linarith [c.qu_pos,c.separation]

theorem δ_pos : 0 < c.δ := one_div_pos.mpr (mul_pos c.Q_pos c.qu_pos)
theorem ε_pos : 0 < c.ε := one_div_pos.mpr (mul_pos c.Q_pos c.qv_pos)

theorem δ_mul : c.δ*c.qu = 1/c.Q := by
  have := c.qu_pos
  unfold δ
  field_simp

theorem ε_mul : c.ε*c.qv = 1/c.Q := by
  have := c.qv_pos
  unfold ε
  field_simp

theorem ε_small : c.ε ≤ c.δ/4 := by
  have := c.Q_pos
  have := c.qu_pos
  have := c.qv_pos
  unfold ε δ
  field_simp
  simpa only [mul_comm] using c.separation

theorem σ_pos : 0 < sigma c.κ := by
  have hk : (0:ℚ) < c.κ := by linarith [c.k_ge]
  unfold sigma
  positivity

theorem σ_credit : sigma c.κ * (c.κ+2) ≤ 1 := by
  have hk : (0:ℚ) < c.κ := by linarith [c.k_ge]
  unfold sigma
  field_simp
  nlinarith [c.k_ge]

theorem σ_le : sigma c.κ * (4*(c.d+1)) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ c.σ_pos.le) c.σ_credit
  linarith [c.k_large,c.k_ge]

theorem σ_one : sigma c.κ ≤ 1 :=
  (le_mul_of_one_le_right c.σ_pos.le (by linarith [c.k_ge] : (1:ℚ) ≤ c.κ+2)).trans c.σ_credit

theorem σ_N : sigma c.κ * c.N * c.ε ≤ c.δ/2 := by
  have := c.Q_pos
  have := c.qu_pos
  have := c.qv_pos
  have hn : 0 ≤ c.N := by linarith [c.N_ge]
  have h := mul_le_mul_of_nonneg_left c.qu_le (mul_nonneg c.σ_pos.le hn)
  have he := mul_le_mul_of_nonneg_right c.σ_le (mul_nonneg hn c.Q_pos.le)
  unfold δ ε
  field_simp
  linarith [c.qv_half]

theorem σ_z : sigma c.κ * c.ε*c.Q*((c.z:ℚ)+1) ≤ c.δ*c.qu := by
  rw [c.δ_mul,← c.ε_mul]
  have he : c.Q*((c.z:ℚ)+1) ≤ c.qv := by
    refine le_trans ?_ c.qv_ge
    linarith [c.Q_pos,mul_le_mul_of_nonneg_right c.k_ge c.Q_pos.le]
  have h := mul_le_mul_of_nonneg_left he c.ε_pos.le
  linarith [mul_le_mul_of_nonneg_right c.σ_one
    (by have := c.Q_pos;have := c.ε_pos;positivity : 0 ≤ c.ε*c.Q*((c.z:ℚ)+1))]

theorem J_mul : c.J*c.Q = c.P := rate_mul (List.cons_ne_nil _ _)
theorem premium : c.B - c.J*c.A = 1/c.Q := suffix_premium _ _

theorem pu_eq : c.pu - c.J*c.qu = 1/c.Q := by
  unfold pu qu
  linarith [c.premium,congrArg (fun r : ℚ => c.d*r) c.J_mul]

theorem suffix_eq : c.B - c.V*c.A = c.N*c.ε*c.Q := by
  have h := c.ε_mul
  unfold qv at h
  unfold V
  linarith [c.premium]

theorem old_counts :
    qm (blank (c.n+1) ++ c.old) = c.Q ∧ q (blank (c.n+1) ++ c.old) = c.qu := by
  obtain ⟨hm,_,hq,_⟩ := blank_counts (c.n+1) c.old
  rw [hm,hq,old,qm_next,q_next]
  refine ⟨rfl,?_⟩
  simp only [qu,Q,A,d,s,Nat.cast_succ];ring

theorem old_low : low (blank (c.n+1) ++ c.old) = c.J := by
  rw [blank_low];exact low_next _ _

theorem old_gap : gap (blank (c.n+1) ++ c.old) = c.δ := by
  rw [gap,c.old_counts.1,c.old_counts.2,mul_comm]
  rfl

theorem old_price : price (blank (c.n+1) ++ c.old) 0 c.z = c.π₀ := by
  rw [price_zero (by simp [old]),c.old_low,c.old_gap];rfl

theorem new_low :
    low ((c.z+c.κ)::c.s) = c.V := by
  have hq : qm ((c.z+c.κ)::c.s) = c.qv := by
    rw [qm_cons,qv,N,Q,A,s,q_step]
    push_cast;ring
  have hp : pm ((c.z+c.κ)::c.s) = c.N*c.P - c.B := by
    rw [pm_cons,N,P,B,s,p_step]
    push_cast;ring
  rw [low,hp,hq,div_eq_iff c.qv_pos.ne']
  have he := c.suffix_eq
  unfold qv
  unfold V at *
  linarith [congrArg (fun r : ℚ => c.N*r) c.J_mul]

theorem new_price :
    price (blank c.n ++ (c.z+c.κ)::c.s) 0 0 = c.V := by
  rw [price_base (by simp),blank_low,c.new_low]

theorem good : c.prices.Good := by
  have hv : 0 ≤ c.V := by rw [← c.new_low];exact zero_le_one.trans (low_ge _)
  have hj : 0 ≤ c.J := by unfold V at hv;linarith [c.ε_pos]
  exact ⟨add_nonneg hj (mul_nonneg (theta_nn _) c.δ_pos.le),hj,hv⟩

end Context
end VASS.Gen.Higher
