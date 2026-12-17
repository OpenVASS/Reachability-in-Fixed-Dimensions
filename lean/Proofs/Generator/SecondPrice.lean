import Proofs.Generator.Transfers

namespace VASS.Gen.Second

def weights (N h z x : ℕ) (l : Digits) : Coeff :=
  ⟨plusGap x l,gap (x::l)/2,gap (x::l)/2*half (h+z),rho N⟩

variable {N h z x n : ℕ} {l : Digits}

theorem weights_ok (hlen : l.length ≤ N) (hn : n ≤ z) (h x : ℕ) :
    (weights N h z x l).OK n := by
  have hp := half_pos (h+z)
  have hg := gap_pos (List.cons_ne_nil x l)
  refine ⟨plus_pos _ _,div_pos hg (by norm_num),?_,rho_pos _,rho_small _,rho_gap hlen _,?_⟩
  · exact mul_nonneg (by positivity) hp.le
  · exact mul_le_mul_of_nonneg_left (half_anti (by omega)) (by positivity : 0 ≤ gap (x::l)/2)

theorem c_le_rate (N h z x : ℕ) (l : Digits) :
    (weights N h z x l).c ≤ rate (x::l) := by
  have hg := gap_pos (List.cons_ne_nil x l)
  change gap _/2*half _ ≤ _
  rw [rate_eq (List.cons_ne_nil _ _)]
  linarith [low_ge (x::l),mul_le_of_le_one_right (by positivity : 0 ≤ gap (x::l)/2)
    (half_le (h+z))]

theorem entry_exact (N z x : ℕ) (l : Digits) :
    price ((x+1)::l) 0 z = rate (x::l) + (weights N 0 z x l).a z := by
  rw [price_zero (List.cons_ne_nil _ _),low_next,plus_eq,Coeff.a_eq]
  simp [weights,mul_comm]

theorem entry_le (hlen : l.length ≤ N) (h z x : ℕ) :
    rate (x::l) + (weights N h z x l).a z ≤ price ((x+1)::l) h z := by
  cases h with
  | zero => exact (entry_exact ..).ge
  | succ h =>
    have he := (weights_ok hlen (le_refl z) (h+1) x).a_high
    change _ ≤ plusGap x l/2 at he
    rw [price,plus_eq,show rate ((x+1)::l) = _ from upper_eq x l]
    linarith [mul_le_mul_of_nonneg_right (factor_small (Nat.succ_pos h) z) (plus_pos x l).le]

theorem enter (hlen : l.length ≤ N) (h z x : ℕ) {a : Bank} (ha : a.OK) :
    (Prices.flat (price ((x+1)::l) h z)).slack a ≤
      ((weights N h z x l).prices (rate (x::l)) z z).slack a := by
  have e := entry_le hlen h z x
  have ok := weights_ok hlen (le_refl z) h x
  exact Prices.mono e ((add_le_add_right ok.t_le _).trans e)
    (((sub_le_self _ ok.cpos).trans (le_add_of_nonneg_right ok.a_nn)).trans e) ha

theorem exit_exact (N h z x : ℕ) (l : Digits) :
    price (x::l) (h+z+1) 0 = rate (x::l) - (weights N h z x l).c := by
  rw [price,g_zero,half_succ]
  unfold weights
  dsimp only
  ring

theorem exit_le {i : ℕ} (e : i+n = h+z+1) (N x : ℕ) (l : Digits) :
    price (x::l) i n ≤ rate (x::l) - (weights N h z x l).c := by
  rw [← exit_exact]
  cases n with
  | zero => rw [Nat.add_zero] at e;rw [e]
  | succ n =>
    have he : i ≤ h+z := by omega
    rw [price,price,half_succ,g_zero]
    have hi := mul_le_mul_of_nonneg_left (g_ge (n+1)) (half_pos i).le
    have hg := (gap_pos (List.cons_ne_nil x l)).le
    linarith [mul_le_mul_of_nonneg_right (half_anti he) hg,mul_le_mul_of_nonneg_right hi hg]

end VASS.Gen.Second
