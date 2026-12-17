import Proofs.Generator.Fractions

/-! The invariant coefficient π. The list excludes h and includes the
bounded digit in finite control. -/

namespace VASS.Gen

def half (n : ℕ) : ℚ := 1 / 2^n
def g (z : ℕ) : ℚ := 1 + 1 / (z+1)
def theta (z : ℕ) : ℚ := z / (2*(z+1))

def price (l : Digits) (h z : ℕ) := rate l - half h * g z * gap l / 2

@[simp] theorem half_zero : half 0 = 1 := by simp [half]
theorem half_pos (n : ℕ) : 0 < half n := by unfold half;positivity
theorem half_succ (n : ℕ) : half (n+1) = half n / 2 := by
  rw [half,half,pow_succ,div_div]
theorem half_add (m n : ℕ) : half (m+n) = half m * half n := by
  rw [half,half,half,pow_add,div_mul_div_comm,one_mul]

theorem half_anti {m n : ℕ} (h : m ≤ n) : half n ≤ half m := by
  unfold half
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) h

theorem half_le (n : ℕ) : half n ≤ 1 := by
  simpa only [half_zero] using half_anti (Nat.zero_le n)

theorem half_le_half {n : ℕ} (hn : 0 < n) : half n ≤ 1/2 := by
  simpa only [half_succ,half_zero] using half_anti hn

@[simp] theorem g_zero : g 0 = 2 := by norm_num [g]

theorem g_le (z : ℕ) : g z ≤ 2 := by
  have he : (1:ℚ) / (z+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold g
  linarith

theorem g_ge (z : ℕ) : 1 ≤ g z := by
  unfold g
  exact le_add_of_nonneg_right (by positivity)

theorem g_anti {m n : ℕ} (h : m ≤ n) : g n ≤ g m := by
  unfold g
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ h)) _

theorem theta_eq (z : ℕ) : theta z = 1 - g z / 2 := by
  unfold theta g
  field_simp
  ring

@[simp] theorem theta_zero : theta 0 = 0 := by simp [theta]
theorem theta_nn (z : ℕ) : 0 ≤ theta z := by unfold theta;positivity
theorem theta_le (z : ℕ) : theta z ≤ 1/2 := by
  rw [theta_eq];linarith [g_ge z]

theorem theta_succ_ge (n : ℕ) : 1/4 ≤ theta (n+1) := by
  unfold theta
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α := ℚ) n]

theorem factor_le (h z : ℕ) : half h * g z ≤ 2 :=
  (mul_le_mul (half_le h) (g_le z) (zero_le_one.trans (g_ge _)) zero_le_one).trans
    (by norm_num)

theorem factor_small {h : ℕ} (hh : 0 < h) (z : ℕ) : half h * g z ≤ 1 :=
  (mul_le_mul (half_le_half hh) (g_le z) (zero_le_one.trans (g_ge _))
    (by norm_num)).trans (by norm_num)

theorem price_zero {l : Digits} (hl : l ≠ []) (z : ℕ) :
    price l 0 z = low l + theta z * gap l := by
  rw [price,half_zero,theta_eq,rate_eq hl]
  ring

theorem price_base {l : Digits} (hl : l ≠ []) : price l 0 0 = low l := by
  rw [price_zero hl,theta_zero,zero_mul,add_zero]

theorem price_low {l : Digits} (hl : l ≠ []) (h z : ℕ) : low l ≤ price l h z := by
  rw [price,rate_eq hl]
  linarith [mul_le_mul_of_nonneg_right (factor_le h z) (gap_pos hl).le]

theorem price_pos {l : Digits} (hl : l ≠ []) (h z : ℕ) : 0 < price l h z :=
  zero_lt_one.trans_le ((low_ge _).trans (price_low hl _ _))

theorem price_rate {l : Digits} (hl : l ≠ []) (h z : ℕ) : price l h z ≤ rate l := by
  have h₁ := half_pos h
  have h₂ := zero_lt_one.trans_le (g_ge z)
  have h₃ := gap_pos hl
  exact sub_le_self _ (by positivity)

theorem price_le_h {l : Digits} (hl : l ≠ []) (h z : ℕ) : price l 0 z ≤ price l h z := by
  rw [price,price,half_zero,one_mul]
  have hg := mul_le_mul_of_nonneg_right (half_le h) (zero_le_one.trans (g_ge z))
  linarith [mul_le_mul_of_nonneg_right hg (gap_pos hl).le]

theorem price_large {l : Digits} (hl : l ≠ []) {h : ℕ} (hh : 0 < h) (z : ℕ) :
    price l 0 z + gap l / 4 ≤ price l h z := by
  rw [price,price,half_zero]
  have hg := mul_le_mul_of_nonneg_right (half_le_half hh) (zero_le_one.trans (g_ge z))
  have hg' := mul_le_mul_of_nonneg_right (g_ge z) (gap_pos hl).le
  linarith [mul_le_mul_of_nonneg_right hg (gap_pos hl).le]

theorem low_prefix (a l : Digits) : low l ≤ low (a ++ l) := by
  induction a with
  | nil => exact le_rfl
  | cons x a ih => exact ih.trans (low_cons_ge _ _)

theorem rate_prefix (a : Digits) {l : Digits} (hl : l ≠ []) :
    rate (a ++ l) ≤ rate l := by
  induction a with
  | nil => exact le_rfl
  | cons x a ih => exact (rate_cons_le x (by simp [hl] : a ++ l ≠ [])).trans ih

def blank (n : ℕ) := List.replicate n 0

@[simp] theorem blank_nil : blank 0 = [] := rfl
theorem blank_succ (n : ℕ) : blank (n+1) = 0 :: blank n := List.replicate_succ
@[simp] theorem blank_length (n : ℕ) : (blank n).length = n := by simp [blank]
theorem blank_snoc (n : ℕ) : blank (n+1) = blank n ++ [0] := by
  exact List.replicate_succ'

theorem blank_counts (n : ℕ) (l : Digits) :
    qm (blank n ++ l) = qm l ∧ pm (blank n ++ l) = pm l ∧
    q (blank n ++ l) = q l + n*qm l ∧ p (blank n ++ l) = p l + n*pm l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [blank_succ,List.cons_append]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    simp only [qm_cons,pm_cons,q_cons,p_cons,h₁,h₂,h₃,h₄,Nat.cast_succ,Nat.cast_zero]
    refine ⟨by ring,by ring,by ring,by ring⟩

theorem blank_low (n : ℕ) (l : Digits) : low (blank n ++ l) = low l := by
  obtain ⟨he,hf,_⟩ := blank_counts n l
  rw [low,low,he,hf]

theorem initial_price (n x z : ℕ) :
    price (blank n ++ [x]) 0 z = x + 1 + theta z / (n+1) := by
  obtain ⟨hm,_,hq,_⟩ := blank_counts n [x]
  rw [price_zero (by simp),blank_low,gap,hq,hm]
  simp only [low,qm_cons,q_cons,pm_cons,qm_nil,pm_nil,q_nil,p_nil]
  field_simp
  ring

theorem positive_prefix (a l : Digits) (hl : l ≠ []) (ha : a ≠ blank a.length) :
    rate (blank a.length ++ l) ≤ low (a ++ l) := by
  induction a with
  | nil => exact (ha rfl).elim
  | cons x a ih =>
    rw [List.length_cons,blank_succ,List.cons_append,List.cons_append]
    by_cases h : a = blank a.length
    · have hx : x ≠ 0 := by
        intro he
        apply ha
        rw [List.length_cons,blank_succ,he]
        exact congrArg (List.cons _) h
      rw [← h]
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
      rw [low_next]
      clear ha hx
      induction y with
      | zero => exact le_rfl
      | succ y ih =>
        exact ih.trans ((low_next y (a ++ l)) ▸ low_rate (List.cons_ne_nil (y+1) (a++l)))
    · exact (rate_cons_le 0 (by simp [hl])).trans ((ih h).trans (low_cons_ge _ _))

end VASS.Gen
