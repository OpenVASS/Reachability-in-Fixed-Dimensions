import Proofs.Generator.Payments

/-! Exact higher payments. The groups spend only m and money, while
the closing suffix can spend the credit already deposited in p. -/

namespace VASS.Gen.Higher

open Action

structure Block (P : Action Bank) (u : Bank) : Prop where
  full : Full P u
  m : u.m ≤ 0
  t : 0 ≤ u.t
  park : 0 ≤ u.park
  amt : u.amt ≤ 0

namespace Block

variable {P R : Action Bank} {u v : Bank}

theorem seq (h : Block P u) (g : Block R v) : Block (P.seq R) (u+v) := by
  refine ⟨h.full.seq g.full ?_,add_nonpos h.m g.m,add_nonneg h.t g.t,
    add_nonneg h.park g.park,add_nonpos h.amt g.amt⟩
  intro a ha hb
  simp only [Bank.OK,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add] at hb ⊢
  exact ⟨by linarith [g.m],add_nonneg ha.2.1 h.t,add_nonneg ha.2.2.1 h.park,
    by linarith [g.amt]⟩

theorem bounded (h : Block P u) (n : ℕ) : Block (P.bounded n) ((n:ℚ) • u) :=
  ⟨h.full.bounded n,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.m,
    mul_nonneg (Nat.cast_nonneg _) h.t,mul_nonneg (Nat.cast_nonneg _) h.park,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.amt⟩

theorem rep (h : Block P u) (n : ℕ) : Block (P.rep n) ((n:ℚ) • u) :=
  {h.bounded n with full := h.full.rep n}

theorem mono (h : Block P u) (g : ∀ ⦃a b⦄, P a b → R a b) : Block R u :=
  {h with full := fun _ _ ha hb e => g (h.full ha hb e)}

end Block

namespace Context

variable (c : Context)

theorem tree_block {w r : ℚ} (hw : 2 ≤ w) (hr : 0 ≤ r) (hr' : r ≤ c.κ+2) (l : Digits) :
    Block (tree (cost c.κ w r) l 1) ((cost c.κ w r).eff (q l) (p l)) := by
  have he := (mul_le_mul_of_nonneg_left hr' c.σ_pos.le).trans c.σ_credit
  refine ⟨(tree_ord _ _).full,?_,?_,?_,?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith : -w ≤ 0) (q_nn l)
  · exact mul_nonneg (by linarith : 0 ≤ w-1-sigma c.κ*r) (q_nn l)
  · exact mul_nonneg (mul_nonneg c.σ_pos.le hr) (q_nn l)
  · exact neg_nonpos.mpr (mul_nonneg zero_le_one (p_nn l))

def change (w r : ℚ) : Bank :=
  (cost c.κ w r).eff c.Q c.P +
    ((cost c.κ w 0).eff ((↑(c.n+1:ℕ):ℚ)*c.Q) ((↑(c.n+1:ℕ):ℚ)*c.P) +
      (cost c.κ w 0).eff c.A c.B)

theorem group_block {w r : ℚ} (hw : 2 ≤ w) (hr : 0 ≤ r) (hr' : r ≤ c.κ+2) :
    Block (group c.κ c.n w r c.s) (c.change w r) := by
  have h := c.tree_block hw (r := 0) le_rfl (by linarith [c.k_ge])
  unfold change
  rw [Tariff.mul]
  exact (c.tree_block hw hr hr' _).seq (((h _).rep _).seq (h c.l))

theorem change_m (w r : ℚ) : (c.change w r).m = -w*c.qu := by
  simp only [change,Bank.m_add,cost,Tariff.eff,Bank.m,qu,d,Nat.cast_succ];ring

theorem change_p (w r : ℚ) : (c.change w r).park = sigma c.κ*r*c.Q := by
  simp [change,cost,Tariff.eff,Bank.park]

theorem change_slack (w r : ℚ) : c.prices.slack (c.change w r) = c.gain w r := by
  rw [change,Prices.slack_add,Prices.slack_add,c.cost_price,c.cost_price,c.cost_price]
  have h := c.pu_eq
  rw [← c.δ_mul] at h
  unfold gain qu d
  unfold qu pu d at h
  push_cast
  linarith

theorem single_exact (e : c.z = 0) :
    c.prices.slack ((cost c.κ 2 (c.κ+1)).eff c.Q c.P) = c.due := by
  rw [c.cost_price,c.J_mul,due,N,e,theta_zero]
  push_cast
  ring

theorem exact_block : ∃ u : Bank,
    Block (many c.κ c.n c.z c.s ∣ₐ single c.κ c.s) u ∧ u.m < 0 ∧
    u.park = sigma c.κ*c.N*c.Q ∧ c.prices.slack u = c.due := by
  cases e : c.z with
  | zero =>
    have h := c.tree_block (w := 2) (r := c.κ+1) le_rfl (by positivity)
      (by linarith) c.s
    refine ⟨_,h.mono (fun _ _ h => .inr h),?_,?_,c.single_exact e⟩
    · change -2*c.Q < 0
      linarith [c.Q_pos]
    · change sigma c.κ*(c.κ+1)*c.Q = _
      rw [N,e,Nat.cast_zero,zero_add]
  | succ r =>
    have h₁ := c.group_block (w := 4) (r := c.κ+2) (by norm_num) (by positivity) le_rfl
    have h₂ := c.group_block (w := 2) (r := 1) le_rfl zero_le_one (by linarith [c.k_ge])
    refine ⟨_,(h₁.seq (h₂.bounded r)).mono (fun _ _ h => .inl ⟨r,rfl,h⟩),?_,?_,?_⟩
    · rw [Bank.m_add,Bank.m_mul,c.change_m,c.change_m]
      linarith [c.qu_pos,mul_nonneg (Nat.cast_nonneg (α := ℚ) r) c.qu_pos.le]
    · rw [Bank.park_add,Bank.park_mul,c.change_p,c.change_p,N,e,Nat.cast_succ]
      ring
    · have h : ∀ u : Bank, c.prices.slack ((r:ℚ) • u) = (r:ℚ)*c.prices.slack u := by
        intro u
        simp only [Prices.slack,Prices.due,Bank.amt_mul,Bank.m_mul,Bank.t_mul,Bank.park_mul]
        ring
      rw [Prices.slack_add,h,c.change_slack,c.change_slack,c.gain_exact e]

theorem exact_pay : ∃ u : Bank, Full (pay c.κ c.n c.z c.s) u ∧
    u.m < 0 ∧ 0 ≤ u.t ∧ 0 < u.park ∧ c.prices.slack u = 0 := by
  obtain ⟨u,h,hm,hp,hs⟩ := c.exact_block
  let v := (close c.κ).eff c.A c.B
  have hvm : v.m = 0 := zero_mul _
  have hvt : v.t = 0 := zero_mul _
  have hvp : v.park ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c.σ_pos.le) c.A_nn
  have hva : v.amt ≤ 0 := neg_nonpos.mpr (mul_nonneg c.σ_pos.le (p_nn _))
  have hv : Full (tree (close c.κ) c.l 1) v := (tree_ord _ _).full
  refine ⟨u+v,h.full.seq hv ?_,?_,?_,?_,?_⟩
  · intro a _ hb
    simp only [Bank.OK,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add] at hb ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [Bank.m_add,hvm,add_zero];exact hm
  · rw [Bank.t_add,hvt,add_zero];exact h.t
  · rw [Bank.park_add,hp]
    change 0 < sigma c.κ*c.N*c.Q+(-sigma c.κ)*c.A
    have he := mul_pos c.σ_pos c.qv_pos
    unfold qv at he
    linarith
  · rw [Prices.slack_add,hs,show v = (close c.κ).eff c.A c.B from rfl,c.close_price,c.suffix_eq,due]
    ring

theorem payments_full {a : Bank} (ha : Balanced (.flat c.π₀) a)
    (hm : 0 < a.m) (ht : a.t = 0) (hp : a.park = 0) :
    ∃ b : Bank, Bulk (payments c.κ c.n c.z c.s) a b ∧ Balanced (.flat c.V) b ∧ Parked b := by
  have he : Balanced c.prices a :=
    ha.change (by simp [Prices.due,Prices.flat,prices,ht,hp])
  obtain ⟨u,hu,hu₁,hu₂,hu₃,hs⟩ := c.exact_pay
  obtain ⟨b,e,hb,hb₁,_,hb₃⟩ := hu.exhaust_m c.good he hs hu₁ hu₂ hu₃.le
  obtain ⟨d,g,hd,hd₁,hd₂,hd₃⟩ :=
    delete_full (List.cons_ne_nil c.x c.l) c.good rfl hb
  have hd' := hd₁.trans hb₁
  refine ⟨_,e.seq g,hd.change ?_,hd',hd₂,?_⟩
  · simp [Prices.due,Prices.flat,prices,hd',hd₂]
  · rw [hd₃,hb₃,hp,zero_add]
    exact mul_pos (div_pos hm (neg_pos.mpr hu₁)) hu₃

end Context
end VASS.Gen.Higher
