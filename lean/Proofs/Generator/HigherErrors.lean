import Proofs.Generator.HigherSlack

/-!
The deficit inequalities for higher payments. The factor 3 is applied
before converting from J to Jᵤ. Keeping the deficit multiplied by A
avoids any division by the count of an empty suffix.
-/

namespace VASS.Gen.Higher.Context

variable (c : Context)

theorem compensate {T R : ℚ} (h : T ≤ c.Q*c.A*R) (hr : 0 ≤ R) :
    3*c.δ*T ≤ R := by
  have := c.Q_pos
  have := c.qu_pos
  have he := mul_le_mul_of_nonneg_right c.qu_ge (mul_nonneg c.Q_pos.le hr)
  unfold δ
  field_simp
  linarith

theorem ordinary_error {r T M : ℚ} (v : Visits c.s (r*c.Q) (r*c.P) T M) :
    3*c.δ*(r*c.Q-T) ≤ c.J*T - M := by
  have hg : M ≤ c.J*T := v.many_ordinary (n := r) (List.cons_ne_nil c.x c.l)
  apply c.compensate _ (sub_nonneg.mpr hg)
  have e : r*c.Q - T ≤ c.A * (c.Q*(r*c.P - M) - c.P*(r*c.Q - T)) :=
    v.loss.suffix
  have hp := congrArg (fun y : ℚ => c.A*T*y) c.J_mul
  dsimp only at hp
  linarith

theorem one_error {T M : ℚ} (v : Visits c.s c.Q c.P T M) :
    3*c.δ*(c.Q-T) ≤ c.J*T - M := by
  simpa only [one_mul] using c.ordinary_error (r := 1) (T := T) (M := M) (by simpa)

theorem suffix_error {T M : ℚ} (v : Visits c.l c.A c.B T M) :
    3*c.δ*(c.A-T) ≤ 1/c.Q - (M-c.J*T) := by
  apply c.compensate (R := 1/c.Q - (M-c.J*T)) _ (sub_nonneg.mpr (v.suffix (x := c.x)))
  have he : 0 ≤ c.A*(c.B-M) - c.B*(c.A-T) := v.loss.bounds.2.2.2.1
  have h := mul_nonneg c.Q_pos.le he
  rw [← c.premium]
  have hp : c.Q*(c.B-c.J*c.A) = 1 := by rw [c.premium,mul_one_div,div_self c.Q_pos.ne']
  linarith [congrArg (fun y : ℚ => (c.A-T)*y) hp]

theorem final_error {T M : ℚ} (v : Visits c.l c.A c.B T M) :
    M-c.V*T ≤ c.N*c.ε*c.Q := by
  rw [← c.suffix_eq]
  have h := mul_le_mul_of_nonneg_left v.le c.ε_pos.le
  have h' : M-c.J*T ≤ 1/c.Q := v.suffix (x := c.x)
  unfold V
  linarith [c.premium]

theorem group_error {T M Z A S B : ℚ} (first : Visits c.s c.Q c.P T M)
    (rest : Visits c.s ((↑(c.n+1:ℕ):ℚ)*c.Q) ((↑(c.n+1:ℕ):ℚ)*c.P) Z A)
    (last : Visits c.l c.A c.B S B) :
    c.Q-T ≤ c.qu-(T+Z+S) ∧
    3*c.δ*(c.qu-(T+Z+S)) ≤ 1/c.Q + c.J*(T+Z+S) - (M+A+B) := by
  have he := c.ordinary_error rest
  have hr := rest.le
  rw [Nat.cast_succ] at he hr
  unfold qu d
  exact ⟨by linarith [last.le],by linarith [c.one_error first,c.suffix_error last]⟩

/-- On the full group the gain has this value. Every omitted node
can only increase the gain. -/
def gain (w r : ℚ) : ℚ :=
  (w*theta c.z-1)*c.δ*c.qu + sigma c.κ*r*c.ε*c.Q

theorem gain_le {w r U M T : ℚ} (hw : w ≤ 4) (hr' : r ≤ c.κ+2)
    (ht : T ≤ c.Q) (hq : c.Q-T ≤ c.qu-U) (he : 3*c.δ*(c.qu-U) ≤ 1/c.Q + c.J*U-M) :
    c.gain w r ≤ c.J*U - M + w*theta c.z*c.δ*U + sigma c.κ*r*c.ε*T := by
  have hc := (sub_nonneg.mpr ht).trans hq
  have hw' : w * theta c.z ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right hw (theta_nn c.z),theta_le c.z]
  have hr'' : sigma c.κ*r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr' c.σ_pos.le).trans c.σ_credit
  have hv : sigma c.κ*r*c.ε ≤ c.δ := by
    linarith [mul_le_mul_of_nonneg_right hr'' c.ε_pos.le,c.ε_small,c.δ_pos]
  have h₁ := mul_le_mul_of_nonneg_right hw' (mul_nonneg c.δ_pos.le hc)
  have h₂ := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr ht)
  have h₃ := mul_le_mul_of_nonneg_left hq c.δ_pos.le
  unfold gain
  linarith [c.δ_mul]

theorem more_nonpos : c.gain 2 1 ≤ 0 := by
  have h : (2*theta c.z-1)*((c.z:ℚ)+1) = -1 := by
    unfold theta
    field_simp
    ring
  apply nonpos_of_mul_nonpos_left _ (by positivity : 0 < (c.z:ℚ)+1)
  unfold gain
  linarith [c.σ_z,congrArg (fun y : ℚ => y*c.δ*c.qu) h]

def due : ℚ := sigma c.κ*c.N*c.ε*c.Q

theorem gain_exact {r : ℕ} (e : c.z = r+1) :
    c.gain 4 (c.κ+2) + (r:ℚ)*c.gain 2 1 = c.due := by
  have he : (4*theta c.z-1) + r*(2*theta c.z-1) = 0 := by
    rw [theta,e]
    push_cast
    field_simp
    ring
  have hn : c.N = c.κ+2+(r:ℚ) := by unfold N;rw [e];push_cast;ring
  rw [gain,gain,due,hn]
  linear_combination c.δ*c.qu*he

theorem gain_many {n : ℕ} (h : n+1 ≤ c.z) :
    c.due ≤ c.gain 4 (c.κ+2) + (n:ℚ)*c.gain 2 1 := by
  obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero (show c.z ≠ 0 by omega)
  rw [← c.gain_exact e]
  exact add_le_add_right (mul_le_mul_of_nonpos_right
    (by exact_mod_cast (show n ≤ r by omega)) c.more_nonpos) _

theorem single_le {T M : ℚ} (v : Visits c.s c.Q c.P T M) :
    c.due ≤ c.J*T-M + 2*theta c.z*c.δ*T + sigma c.κ*(c.κ+1)*c.ε*T := by
  have he := mul_le_mul_of_nonneg_right c.σ_N (sub_nonneg.mpr v.le)
  have h : sigma c.κ*c.N*c.ε ≤ 2*theta c.z*c.δ + sigma c.κ*(c.κ+1)*c.ε := by
    cases e : c.z with
    | zero => rw [N,e,theta_zero];ring_nf;exact le_rfl
    | succ n =>
      have he := mul_le_mul_of_nonneg_right (theta_succ_ge n) c.δ_pos.le
      have h := mul_nonneg (mul_nonneg c.σ_pos.le (by positivity : 0 ≤ (c.κ:ℚ)+1)) c.ε_pos.le
      linarith [c.σ_N]
  unfold due
  linarith [mul_le_mul_of_nonneg_right h v.t,c.one_error v,
    mul_nonneg c.δ_pos.le (sub_nonneg.mpr v.le)]

end VASS.Gen.Higher.Context
