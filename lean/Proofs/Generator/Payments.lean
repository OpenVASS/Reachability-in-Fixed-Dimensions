import Proofs.Generator.HigherErrors

/-! Section 7. A payment contains a variable number of groups. We
retain an additive lower bound on the slack change at each stage. -/

namespace VASS.Gen.Higher

open Action

def cost (κ : ℕ) (w r : ℚ) : Tariff :=
  ⟨-w,w-1-sigma κ*r,sigma κ*r,1⟩

def close (κ : ℕ) : Tariff := ⟨0,0,-sigma κ,sigma κ⟩

def group (κ n : ℕ) (w r : ℚ) (l : Digits) :=
  tree (cost κ w r) l 1 ;;ₐ (tree (cost κ w 0) l 1).rep (n+1) ;;ₐ
    tree (cost κ w 0) l.tail 1

def many (κ n r : ℕ) (l : Digits) (a b : Bank) : Prop :=
  ∃ j, r = j+1 ∧ (group κ n 4 (κ+2) l ;;ₐ (group κ n 2 1 l).bounded j) a b

def single (κ : ℕ) (l : Digits) := tree (cost κ 2 (κ+1)) l 1
def pay (κ n r : ℕ) (l : Digits) :=
  (many κ n r l ∣ₐ single κ l) ;;ₐ tree (close κ) l.tail 1

def payments (κ n r : ℕ) (l : Digits) := (pay κ n r l).star ;;ₐ deleteT l

theorem group_code (κ n : ℕ) (w r : ℚ) : BCode (group κ n w r) :=
  (BCode.tree (cost κ w r) 1).seq (((BCode.tree (cost κ w 0) 1).rep (n+1)).seq
    (BCode.suffix (cost κ w 0) 1))

theorem many_code (κ n : ℕ) : SCode (many κ n) :=
  ((group_code κ n 4 (κ+2)).stage.seq (group_code κ n 2 1).read).borrow

theorem pay_code (κ n : ℕ) : SCode (pay κ n) :=
  ((many_code κ n).alt (BCode.tree (cost κ 2 (κ+1)) 1).stage).seq
    (BCode.suffix (close κ) 1).stage

theorem payments_code (κ n : ℕ) : SCode (payments κ n) :=
  (pay_code κ n).star.seq delete_code.stage

structure Gain (P : Action Bank) (A : Prices) (r : ℚ) : Prop where
  run : ∀ ⦃a b⦄, P a b → Bank.OK a →
    Bank.OK b ∧ b.scale ≤ a.scale ∧ A.slack a + r ≤ A.slack b

theorem Gain.rep {P : Action Bank} {A : Prices} {r : ℚ} (h : Gain P A r) (n : ℕ) :
    Gain (P.rep n) A (n*r) := by
  induction n with
  | zero =>
    constructor
    rintro a _ rfl ha
    exact ⟨ha,le_rfl,by simp⟩
  | succ n ih =>
    constructor
    rintro a b ⟨s,e,f⟩ ha
    obtain ⟨hs,he,h₁⟩ := h.run e ha
    obtain ⟨hb,hf,h₂⟩ := ih.run f hs
    exact ⟨hb,hf.trans he,by rw [Nat.cast_succ];linarith⟩

namespace Context

variable (c : Context)

theorem cost_scale (w r T M : ℚ) : ((cost c.κ w r).eff T M).scale = -T := by
  simp only [Bank.scale,cost,Tariff.eff,Bank.m,Bank.t,Bank.park];ring

theorem cost_price (w r T M : ℚ) :
    c.prices.slack ((cost c.κ w r).eff T M) =
      c.J*T - M + w*theta c.z*c.δ*T + sigma c.κ*r*c.ε*T := by
  simp only [Prices.slack,Prices.due,prices,π₀,V,cost,Tariff.eff,Bank.m,Bank.t,Bank.park,Bank.amt]
  ring

theorem group_gain {w r : ℚ} (hw : w ≤ 4) (hr : r ≤ c.κ+2) :
    Gain (group c.κ c.n w r c.s) c.prices (c.gain w r) := by
  constructor
  rintro a b ⟨s,e,t,f,g⟩ ha
  obtain ⟨T,M,v,hs,hs'⟩ := (tree_ord _ _).sound e ha
  obtain ⟨Z,A,u,ht,ht'⟩ := ((tree_ord _ _).copies _).sound f hs'
  obtain ⟨S,B,k,hb,hb'⟩ := (tree_ord (cost c.κ w 0) c.l).sound g ht'
  obtain ⟨hq,he⟩ := c.group_error v u k
  have hp := c.gain_le hw hr v.le hq he
  refine ⟨hb',?_,?_⟩
  · rw [hb,ht,hs,Bank.scale_add,Bank.scale_add,Bank.scale_add,
      c.cost_scale,c.cost_scale,c.cost_scale]
    linarith [v.t,u.t,k.t]
  · rw [hb,ht,hs,Prices.slack_add,Prices.slack_add,Prices.slack_add,
      c.cost_price,c.cost_price,c.cost_price]
    linarith

theorem many_gain {r : ℕ} (hr : r ≤ c.z) :
    Gain (many c.κ c.n r c.s) c.prices c.due := by
  constructor
  rintro a b ⟨j,rfl,t,h,n,hn,g⟩ ha
  have h₁ := c.group_gain (w := 4) (r := c.κ+2) le_rfl le_rfl
  have h₂ := c.group_gain (w := 2) (r := 1) (by norm_num) (by linarith [c.k_ge])
  obtain ⟨ht,he,hs⟩ := h₁.run h ha
  obtain ⟨hb,he',hs'⟩ := (h₂.rep n).run g ht
  exact ⟨hb,he'.trans he,by linarith [c.gain_many ((Nat.succ_le_succ hn).trans hr)]⟩

theorem single_gain : Gain (single c.κ c.s) c.prices c.due := by
  constructor
  intro a b e ha
  obtain ⟨T,M,v,hb,hb'⟩ := (tree_ord _ _).sound e ha
  refine ⟨hb',?_,?_⟩
  · rw [hb,Bank.scale_add,c.cost_scale];linarith [v.t]
  · rw [hb,Prices.slack_add,c.cost_price]
    exact add_le_add_right (c.single_le v) _

theorem close_price (T M : ℚ) :
    c.prices.slack ((close c.κ).eff T M) = -(sigma c.κ*(M-c.V*T)) := by
  simp only [Prices.slack,Prices.due,prices,close,Tariff.eff,Bank.m,Bank.t,Bank.park,Bank.amt]
  ring

theorem close_gain : Gain (tree (close c.κ) c.l 1) c.prices (-c.due) := by
  constructor
  intro a b e ha
  obtain ⟨T,M,v,hb,hb'⟩ := (tree_ord _ _).sound e ha
  refine ⟨hb',?_,?_⟩
  · rw [hb,Bank.scale_add]
    simp only [Bank.scale,close,Tariff.eff,Bank.m,Bank.t,Bank.park]
    linarith [mul_nonneg c.σ_pos.le v.t]
  · rw [hb,Prices.slack_add,c.close_price]
    unfold due
    linarith [mul_le_mul_of_nonneg_left (c.final_error v) c.σ_pos.le]

theorem pay_safe {r : ℕ} (hr : r ≤ c.z) :
    Safe (pay c.κ c.n r c.s) c.prices c.prices := by
  constructor
  rintro a b ⟨s,h,g⟩ ha
  have he := h.elim (fun h => (c.many_gain hr).run h ha) (fun h => c.single_gain.run h ha)
  obtain ⟨hb,h₁,h₂⟩ := c.close_gain.run g he.1
  exact ⟨hb,h₁.trans he.2.1,by linarith [he.2.2]⟩

theorem payments_safe {r : ℕ} (hr : r ≤ c.z) :
    Safe (payments c.κ c.n r c.s) (.flat c.π₀) (.flat c.V) :=
  ((c.pay_safe hr).star.seq (delete_safe (List.cons_ne_nil _ _) rfl)).weaken
    (fun _ ha => c.enter ha) (fun _ hb => c.leave hb)

end Context
end VASS.Gen.Higher
