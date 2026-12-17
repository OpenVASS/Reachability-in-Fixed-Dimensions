import Proofs.Generator.Price
import Proofs.Generator.Phases
import Proofs.Growth

/-! Section 5. We telescope the two estimates of Lemma 11 together.
A retained unit carries a price R, and a unit still available to the
rounds carries an additional price v·f(r). -/

namespace VASS.Gen

open Action

theorem G_add (z : ℕ) : G z + 2 = 8*(z+2)*2^z := by
  apply Nat.sub_add_cancel
  have := Nat.le_mul_of_pos_right (8*(z+2)) (Nat.pow_pos (by decide : 0 < 2) (n := z))
  omega

theorem Visits.many_ordinary {l : Digits} (hl : l ≠ []) {n T M : ℚ}
    (h : Visits l (n*q l) (n*p l) T M) : M ≤ rate l * T := by
  have e := h.loss.bounds.2.2.2.1
  unfold Loss.defect at e
  unfold rate
  rw [div_mul_eq_mul_div,le_div_iff₀ (q_pos hl)]
  linarith

theorem Packet.weak {l : Digits} (hl : l ≠ []) {f : Tariff} {R : Action Bank}
    (h : Packet f l (Gen.q l) (Gen.p l) R) {n : ℕ} {a b : Bank} (e : R.bounded n a b) (ha : a.OK) :
    ∃ T M, 0 ≤ T ∧ T ≤ n * Gen.q l ∧ M ≤ rate l * T ∧ b = a + f.eff T M ∧ b.OK := by
  obtain ⟨j,hj,e⟩ := e
  obtain ⟨T,M,g,hb,hb'⟩ := (h.copies j).sound e ha
  exact ⟨T,M,g.t,g.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (q_nn _)),
    g.many_ordinary hl,hb,hb'⟩

namespace Exp

def f (r : ℕ) := theta r + half r / (16*(r+1))

@[simp] theorem f_zero : f 0 = 1/16 := by norm_num [f]

theorem f_nn (n : ℕ) : 0 ≤ f n :=
  add_nonneg (theta_nn _) (div_nonneg (half_pos _).le (by positivity))

theorem f_le (n : ℕ) : f n ≤ 1/2 := by
  unfold f theta
  field_simp
  linarith [half_le n]

theorem f_succ (n : ℕ) : f (n+1) = 1/4 + theta (n+1)*f n := by
  unfold f theta
  rw [half_succ]
  push_cast
  field_simp
  ring

theorem f_inc (n : ℕ) : f n ≤ f (n+1) := by
  induction n with
  | zero => rw [f_succ,f_zero];linarith [theta_nn 1]
  | succ n ih =>
    rw [f_succ (n+1)]
    calc
      _ = 1/4 + theta (n+1)*f n := f_succ _
      _ ≤ _ := by
        have hle : theta (n+1) ≤ theta (n+1+1) := by
          rw [theta_eq,theta_eq]
          linarith [g_anti (Nat.le_succ (n+1))]
        exact add_le_add_right (mul_le_mul hle ih (f_nn _) (theta_nn _)) _

theorem f_mono {m n : ℕ} (h : m ≤ n) : f m ≤ f n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (f_inc _)

theorem identity (z : ℕ) : g (G z) * (1-f z) = g z / 2 := by
  have e : (G z : ℚ)+2 = 8*((z:ℚ)+2)*2^z := by exact_mod_cast G_add z
  unfold g f theta half
  field_simp
  linear_combination -2 * e

/-- Potential of each of the two kinds of scale in an incomplete round. -/
def prices (R v : ℚ) (m t : ℕ) : Prices := ⟨R+v*f m,R+v*f t,R⟩

theorem good {R v : ℚ} (h : 0 ≤ R) (hv : 0 ≤ v) (m t : ℕ) :
    (prices R v m t).Good :=
  ⟨add_nonneg h (mul_nonneg hv (f_nn _)),add_nonneg h (mul_nonneg hv (f_nn _)),h⟩

theorem group_eq (n : ℕ) :
    (2*f (n+1) - 1/2) * (↑(n+1 : ℕ)+1 : ℚ) = f n * (↑(n+1 : ℕ) : ℚ) := by
  rw [f_succ,theta]
  field_simp
  ring

theorem share (n : ℕ) {Q T Z : ℚ} (ht : T ≤ Q) (hz : Z ≤ (↑(n+1 : ℕ) : ℚ) * Q) :
    -(Q-T)/2 ≤ (2*f (n+1) - 1/2) * (T+Z) - f n * Z := by
  let c := 2*f (n+1) - 1/2
  have hc : c ≤ 1/2 := by unfold c;linarith [f_le (n+1)]
  have he : c ≤ f n := by
    have e := group_eq n
    have h := mul_le_mul_of_nonneg_left (show (↑(n+1 : ℕ):ℚ) ≤ ↑(n+1 : ℕ) + 1 by linarith)
      (f_nn n)
    exact le_of_mul_le_mul_right (e.trans_le h) (by positivity)
  have a := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr he)
  have b := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht)
  have d := congrArg (fun x : ℚ => x*Q) (group_eq n)
  dsimp only [c] at *
  linarith

def first : Tariff := ⟨-2,0,3/2,1/2⟩
def more : Tariff := ⟨-2,1,1/2,1/2⟩
def last : Tariff := ⟨-1,0,15/16,1/16⟩

def group (r : ℕ) (l : Digits) :=
  tree first l 1 ;;ₐ (tree more l 1).bounded r

theorem group_code : SCode group :=
  (BCode.tree first 1).stage.seq (BCode.tree more 1).read

def endTrees (l : Digits) := (tree last l 1).star

theorem end_code : BCode endTrees := (BCode.tree last 1).star

variable {l : Digits} {R v : ℚ}

theorem earnings (n : ℕ) (hr : R = rate l - v) (T M Z N : ℚ) :
    (prices R v (n+1) n).slack (first.eff T M + more.eff Z N) =
      v*((2*f (n+1)-1/2)*(T+Z)-f n*Z) + ((rate l*T-M)+(rate l*Z-N))/2 := by
  rw [hr]
  simp only [Prices.slack,Prices.due,prices,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add]
  simp only [Tariff.eff,first,more,Bank.m,Bank.t,Bank.park,Bank.amt]
  ring

theorem group_safe (hl : l ≠ []) (hr : R = rate l - v) (hv : 0 ≤ v) (hg : v ≤ gap l)
    (n : ℕ) : Safe (group (n+1) l) (prices R v (n+1) n) (prices R v (n+1) n) := by
  constructor
  rintro a b ⟨s,h,h'⟩ ha
  obtain ⟨T,M,u,hs,hs'⟩ := (tree_ord _ _).sound h ha
  obtain ⟨Z,N,hz,hz',hn,hb,hb'⟩ := (tree_ord _ _).weak hl h' hs'
  rw [hb,hs,add_assoc] at hb'
  rw [hb,hs,add_assoc,Bank.scale_add,Prices.slack_add,earnings n hr]
  refine ⟨hb', add_le_of_nonpos_right ?_,le_add_of_nonneg_right ?_⟩
  · rw [Bank.scale_add]
    simp only [Bank.scale,Tariff.eff,first,more,Bank.m,Bank.t,Bank.park]
    linarith [u.t]
  · have h₁ := mul_le_mul_of_nonneg_left (share n u.le hz') hv
    have h₂ := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr u.le)
    linarith [u.strong hl]

theorem group_full (hl : l ≠ []) (r : ℕ) :
    Full (group r l) (first.eff (q l) (p l) + (r:ℚ) • more.eff (q l) (p l)) := by
  apply (tree_ord _ _).full.seq ((tree_ord _ _).full.bounded _)
  intro a ha hb
  obtain ⟨hm,ht,hb',hy⟩ := ha
  have hq := q_pos hl
  have hp := p_nn l
  have hr : (0:ℚ) ≤ r := by positivity
  simp only [Bank.OK,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add,Bank.m_mul,
    Bank.t_mul,Bank.park_mul,Bank.amt_mul] at hb ⊢
  simp only [first,more,Tariff.eff,Bank.m,Bank.t,Bank.park,Bank.amt] at *
  exact ⟨by linarith [mul_nonneg hr hq.le],by linarith,by linarith,by linarith [mul_nonneg hr hp]⟩

theorem end_safe (hl : l ≠ []) (hr : R = rate l - v) (hv : 0 ≤ v) :
    Safe (endTrees l) (prices R v 0 0) (.flat R) := by
  have h : Safe (tree last l 1) (prices R v 0 0) (prices R v 0 0) := by
    constructor
    intro a b e ha
    obtain ⟨T,M,u,hb,hb'⟩ := (tree_ord _ _).sound e ha
    rw [hb] at hb'
    rw [hb,Bank.scale_add,Prices.slack_add]
    refine ⟨hb',add_le_of_nonpos_right ?_,le_add_of_nonneg_right ?_⟩
    · simp only [Bank.scale,Tariff.eff,last,Bank.m,Bank.t,Bank.park];linarith [u.t]
    · rw [hr]
      simp only [Prices.slack,Prices.due,prices,f_zero,last,Tariff.eff,
        Bank.m,Bank.t,Bank.park,Bank.amt]
      linarith [u.ordinary hl]
  apply h.star.weaken (fun _ _ => le_rfl)
  intro a ha
  refine Prices.mono (P := prices R v 0 0) (Q := .flat R) ?_ ?_ le_rfl ha
  all_goals
    simp only [prices,Prices.flat,f_zero]
    linarith

end Exp
end VASS.Gen
