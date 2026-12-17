import Proofs.Generator.SecondPrice

/-! The two transfers in a round of section 6. The bound used in the
second transfer counts all remaining argument tokens, including those
which a partial gathering left in I. -/

namespace VASS.Gen.Second

open Action

def plus : Tariff := ⟨-1,3/4,0,1/4⟩
def first (ρ : ℚ) : Tariff := ⟨0,-3/4,ρ/2,3/4-ρ/2⟩
def more : Tariff := ⟨1/2,-3/4,0,1/4⟩

def group (ρ : ℚ) (r : ℕ) (l : Digits) :=
  tree (first ρ) l 1 ;;ₐ (tree more l 1).bounded r

def round (ρ : ℚ) (r : ℕ) (l : Digits) :=
  (tree plus l 2).star ;;ₐ (group ρ r l).star

theorem group_code (ρ : ℚ) : SCode (group ρ) :=
  (BCode.tree (first ρ) 1).stage.seq (BCode.tree more 1).read

theorem round_code (ρ : ℚ) : SCode (round ρ) :=
  (BCode.tree plus 2).star.stage.seq (group_code ρ).star

variable {l : Digits} {w : Coeff} {x r n : ℕ}

theorem plus_eqn (hγ : w.γ = plusGap x l) (n : ℕ) (T M : ℚ) :
    (w.prices (rate (x::l)) (n+1) (n+1)).slack (plus.eff T M) =
      (rate ((x+1)::l)*T-M)/4 := by
  rw [show rate ((x+1)::l) = _ from upper_eq x l,← hγ]
  simp only [Prices.slack,Prices.due,Coeff.prices,Tariff.eff,plus,Bank.m,Bank.t,Bank.park,
    Bank.amt,w.transfer n]
  ring

theorem plus_safe (hγ : w.γ = plusGap x l) (n : ℕ) :
    Safe (tree plus (x::l) 2) (w.prices (rate (x::l)) (n+1) (n+1))
      (w.prices (rate (x::l)) (n+1) (n+1)) := by
  constructor
  intro a b h ha
  obtain ⟨T,M,g,rfl,hb⟩ := (tree_plus _ _ _).sound h ha
  rw [Bank.scale_add,Prices.slack_add,plus_eqn hγ]
  refine ⟨hb,add_le_of_nonpos_right ?_,le_add_of_nonneg_right ?_⟩
  · simp only [Bank.scale,Tariff.eff,plus,Bank.m,Bank.t,Bank.park];linarith [g.t]
  · linarith [g.ordinary (List.cons_ne_nil _ _)]

theorem group_eqn (w : Coeff) (U : ℚ) (n : ℕ) (T M Z A : ℚ) :
    (w.prices U n (n+1)).slack ((first w.ρ).eff T M + more.eff Z A) =
      (3/4-w.ρ/2)*(U*T-M) + (U*Z-A)/4 -
        (w.a n/2*Z - w.ρ*w.c/2*T - 3*w.t (n+1)/4*(T+Z)) := by
  simp only [Prices.slack,Prices.due,Coeff.prices,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add]
  simp only [Tariff.eff,first,more,Bank.m,Bank.t,Bank.park,Bank.amt]
  ring

theorem group_safe (hγ : w.γ = plusGap x l) (hw : w.OK (n+1)) (hr : r ≤ n+1) :
    Safe (group w.ρ r (x::l)) (w.prices (rate (x::l)) n (n+1))
      (w.prices (rate (x::l)) n (n+1)) := by
  constructor
  rintro a b ⟨s,h,h'⟩ ha
  have hl := List.cons_ne_nil x l
  obtain ⟨T,M,u,hs,hs'⟩ := (tree_ord _ _).sound h ha
  obtain ⟨Z,A,hz,hz',hn,hb,hb'⟩ := (tree_ord _ _).weak hl h' hs'
  rw [hb,hs,add_assoc] at hb'
  rw [hb,hs,add_assoc,Bank.scale_add,Prices.slack_add,group_eqn]
  refine ⟨hb', add_le_of_nonpos_right ?_,le_add_of_nonneg_right ?_⟩
  · rw [Bank.scale_add]
    simp only [Bank.scale,Tariff.eff,first,more,Bank.m,Bank.t,Bank.park]
    linarith [u.t,mul_le_mul_of_nonneg_right hw.small u.t]
  · have he := hw.error u.le (hz'.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hr : (r:ℚ) ≤ ↑(n+1:ℕ)) (q_nn _)))
    have hg := mul_le_mul_of_nonneg_right (hγ.le.trans (plus_le_gap x l)) (sub_nonneg.mpr u.le)
    have hd := mul_le_mul_of_nonneg_left (hg.trans (u.strong hl))
      (by linarith [hw.small] : 0 ≤ 3/4-w.ρ/2)
    linarith

theorem round_safe (hγ : w.γ = plusGap x l) (hw : w.OK (n+1)) (hr : r ≤ n+1) :
    Safe (round w.ρ r (x::l)) (w.prices (rate (x::l)) (n+1) (n+1))
      (w.prices (rate (x::l)) n n) := by
  apply Safe.seq ((plus_safe hγ n).star.weaken (fun _ _ => le_rfl)
    (B' := w.prices (rate (x::l)) n (n+1)) ?_)
  · apply (group_safe hγ hw hr).star.weaken (fun _ _ => le_rfl)
    exact fun _ ha => Prices.mono (P := w.prices (rate (x::l)) n (n+1)) (Q := w.prices (rate (x::l)) n n) le_rfl (add_le_add_right hw.t_inc _) le_rfl ha
  · exact fun _ ha => Prices.mono (P := w.prices (rate (x::l)) (n+1) (n+1)) (Q := w.prices (rate (x::l)) n (n+1)) (add_le_add_right hw.a_inc _) le_rfl le_rfl ha

def amount (ρ : ℚ) (r : ℕ) (l : Digits) :=
  (first ρ).eff (q l) (p l) + (r:ℚ) • more.eff (q l) (p l)

theorem group_full (ρ : ℚ) (r : ℕ) (l : Digits) :
    Full (group ρ r l) (amount ρ r l) := by
  apply (tree_ord _ _).full.seq ((tree_ord _ _).full.bounded _)
  intro a ha hb
  have hq := q_nn l
  have hp := p_nn l
  have hr : (0:ℚ) ≤ r := by positivity
  simp only [Bank.OK,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add,Bank.m_mul,
    Bank.t_mul,Bank.park_mul,Bank.amt_mul] at hb ⊢
  simp only [first,more,Tariff.eff,Bank.m,Bank.t,Bank.park,Bank.amt] at *
  exact ⟨by linarith [ha.1],by linarith [mul_nonneg hr hq],by linarith,
    by linarith [mul_nonneg hr hp]⟩

theorem amount_eq (w : Coeff) (n : ℕ) (hl : l ≠ []) :
    (w.prices (rate l) n (n+1)).slack (amount w.ρ (n+1) l) = 0 := by
  unfold amount
  rw [← Tariff.mul,group_eqn,rate_mul hl,
    mul_left_comm (rate l) (↑(n+1:ℕ):ℚ),rate_mul hl]
  linear_combination q l * w.return_eq n

theorem round_full (hγ : w.γ = plusGap x l) (hw : w.OK (n+1)) (hu : w.c ≤ rate (x::l))
    {a : Bank} (ha : Balanced (w.prices (rate (x::l)) (n+1) (n+1)) a)
    (hm : 0 < a.m) (ht : a.t = 0) :
    ∃ b : Bank, Bulk (round w.ρ (n+1) (x::l)) a b ∧
      Balanced (w.prices (rate (x::l)) n n) b ∧ 0 < b.m ∧ b.t = 0 := by
  have hq := q_cons_pos (x+1) l
  have hq' := q_cons_pos x l
  have eq : (w.prices (rate (x::l)) (n+1) (n+1)).slack
      (plus.eff (q ((x+1)::l)) (p ((x+1)::l))) = 0 := by
    rw [plus_eqn hγ,rate_mul (List.cons_ne_nil _ _)]
    ring
  obtain ⟨b,e,hb,hb₁,hb₂,_⟩ := (tree_plus _ _ _).full.exhaust_m (hw.good hu le_rfl) ha eq
    (by change -1*q ((x+1)::l) < 0;linarith) (by change 0 ≤ 3/4*q ((x+1)::l);positivity)
    (by change 0 ≤ 0*q ((x+1)::l);simp)
  have hb' : Balanced (w.prices (rate (x::l)) n (n+1)) b :=
    hb.change (by simp [Prices.due,Coeff.prices,hb₁])
  have ht' : 0 < b.t := by
    change b.t = a.t + a.m / (-(-1*q ((x+1)::l))) * (3/4*q ((x+1)::l)) at hb₂
    rw [hb₂,ht]
    simp only [neg_mul,one_mul,neg_neg]
    positivity
  have em : 0 < (amount w.ρ (n+1) (x::l)).m := by
    simp [amount,first,more,Tariff.eff,Bank.m]
    positivity
  have et : (amount w.ρ (n+1) (x::l)).t < 0 := by
    simp only [amount,Bank.t_add,Bank.t_mul]
    simp only [first,more,Tariff.eff,Bank.t,Nat.cast_succ]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) hq'.le]
  have ep : 0 ≤ (amount w.ρ (n+1) (x::l)).park := by
    have := hw.rpos
    simp [amount,first,more,Tariff.eff,Bank.park]
    positivity
  obtain ⟨c,g,hc,hc₁,hc₂,_⟩ := (group_full _ _ _).exhaust_t (hw.good hu (Nat.le_succ n))
    hb' (amount_eq _ n (List.cons_ne_nil _ _)) em.le et ep
  refine ⟨_,e.seq g,hc.change ?_,?_,hc₁⟩
  · simp [Prices.due,Coeff.prices,hc₁]
  · rw [hc₂,hb₁,zero_add]
    exact mul_pos (div_pos ht' (neg_pos.mpr et)) em

end VASS.Gen.Second
