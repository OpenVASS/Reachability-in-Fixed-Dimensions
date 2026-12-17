import Proofs.Generator.SecondPrice
import Proofs.Generator.Core

/-! Lemma 13. A minus tree provides the temporary tokens used by its
suffix. We check the order as well as the net result of the two payments. -/

namespace VASS.Gen

theorem suffix_premium (x : ℕ) (l : Digits) :
    p l - rate (x::l)*q l = 1/q (x::l) := by
  have := q_cons_pos x l
  unfold rate
  field_simp
  linarith [det_tail x l]

theorem minus_premium {l : Digits} (hl : l ≠ []) :
    pm l - rate l*qm l = -(1/q l) := by
  have := q_pos hl
  unfold rate
  field_simp
  linarith [det l]

theorem gap_mul (l : Digits) :
    gap l * qm l = 1/q l := by
  have := qm_pos l
  unfold gap
  field_simp

theorem q_tail_bound (x : ℕ) (l : Digits) : q l ≤ l.length * qm (x::l) := by
  refine (q_bound l).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [qm_cons]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (q_nn _))

namespace Second

open Action

def minus (ρ : ℚ) : Tariff := ⟨-1,1-ρ-ρ/2,ρ,ρ/2⟩
def suffix (ρ : ℚ) : Tariff := ⟨0,-ρ,0,ρ⟩

def pair (ρ : ℚ) (l : Digits) :=
  tree (minus ρ) l 0 ;;ₐ tree (suffix ρ) l.tail 1

def convertEnd (ρ : ℚ) (l : Digits) := (pair ρ l).star ;;ₐ deleteT l

theorem convert_code (ρ : ℚ) : BCode (convertEnd ρ) :=
  ((BCode.tree (minus ρ) 0).seq (BCode.suffix (suffix ρ) 1)).star.seq delete_code

variable {w : Coeff} {N n x : ℕ} {l : Digits}

theorem earnings (w : Coeff) (U T M Z A : ℚ) :
    (w.prices U 0 0).slack ((minus w.ρ).eff T M + (suffix w.ρ).eff Z A) =
      w.ρ*(w.b*T - (M-U*T)/2 - (A-U*Z)) := by
  simp only [Prices.slack,Prices.due,Coeff.prices,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add]
  simp only [Tariff.eff,minus,suffix,Bank.m,Bank.t,Bank.park,Bank.amt,Coeff.a_zero,Coeff.t_zero]
  ring

theorem pair_safe (hb : w.b = gap (x::l)/2) (hr : 0 ≤ w.ρ) :
    Safe (pair w.ρ (x::l)) (w.prices (rate (x::l)) 0 0) (w.prices (rate (x::l)) 0 0) := by
  constructor
  rintro a b ⟨s,h,h'⟩ ha
  obtain ⟨T,M,g,hs,hs'⟩ := (tree_min _ _).sound h ha
  obtain ⟨Z,A,u,hb',ok⟩ := (tree_ord (suffix w.ρ) l).sound h' hs'
  rw [hb',hs,add_assoc] at ok
  rw [hb',hs,add_assoc,Bank.scale_add,Prices.slack_add,earnings]
  refine ⟨ok,add_le_of_nonpos_right ?_,le_add_of_nonneg_right (mul_nonneg hr ?_)⟩
  · rw [Bank.scale_add]
    simp only [Bank.scale,minus,suffix,Tariff.eff,Bank.m,Bank.t,Bank.park]
    linarith [mul_nonneg hr g.t,mul_nonneg hr u.t]
  · rw [hb]
    have hg := g.minus (List.cons_ne_nil _ _)
    rw [show 2/q (x::l) = 2*(1/q (x::l)) by ring] at hg
    linarith [u.suffix (x := x)]

theorem convert_safe (hb : w.b = gap (x::l)/2) (hw : w.OK n) :
    Safe (convertEnd w.ρ (x::l)) (w.prices (rate (x::l)) n n) (.flat (rate (x::l)-w.c)) := by
  let U := rate (x::l)
  have he : (w.prices U 0 0).t = U := add_zero _
  apply ((pair_safe hb hw.rpos.le).star.seq (delete_safe (List.cons_ne_nil _ _) he)).weaken
  · intro a ha
    apply Prices.mono (P := w.prices U n n) (Q := w.prices U 0 0) _ _ le_rfl ha
    · exact add_le_add_right hw.base _
    · exact add_le_add_right hw.t_nn _
  · intro a ha
    refine Prices.mono (P := w.prices U 0 0) (Q := .flat (U-w.c)) ?_ ?_ le_rfl ha
    · exact (sub_le_self _ hw.cpos).trans (le_add_of_nonneg_right (hw.down (Nat.zero_le _)).a_nn)
    · exact (sub_le_self _ hw.cpos).trans (le_add_of_nonneg_right le_rfl)

def change (ρ : ℚ) (x : ℕ) (l : Digits) :=
  (minus ρ).eff (qm (x::l)) (pm (x::l)) + (suffix ρ).eff (q l) (p l)

theorem change_eq (hb : w.b = gap (x::l)/2) :
    (w.prices (rate (x::l)) 0 0).slack (change w.ρ x l) = 0 := by
  unfold change
  rw [earnings,hb,suffix_premium,minus_premium (List.cons_ne_nil _ _)]
  have he := gap_mul (x::l)
  have hp : gap (x::l)/2*qm (x::l) = 1/q (x::l)/2 := by linarith
  rw [hp]
  ring

theorem change_t (hlen : l.length ≤ N) (x : ℕ) :
    0 ≤ (change (rho N) x l).t := by
  have ha : q l ≤ N * qm (x::l) :=
    (q_tail_bound _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (qm_pos _).le)
  simp only [change,Bank.t_add]
  simp only [minus,suffix,Tariff.eff,Bank.t,rho]
  field_simp
  linarith [qm_pos (x::l),q_nn l]

theorem pair_full {ρ : ℚ} (hr : 0 ≤ ρ) (x : ℕ) (l : Digits) :
    Full (pair ρ (x::l)) (change ρ x l) := by
  apply (tree_min _ _).full.seq (tree_ord (suffix ρ) l).full
  intro a _ hb
  simp only [Bank.OK,Bank.m_add,Bank.t_add,Bank.park_add,Bank.amt_add] at hb ⊢
  simp only [minus,suffix,Tariff.eff,Bank.m,Bank.t,Bank.park,Bank.amt] at *
  exact ⟨by linarith,by linarith [mul_nonneg hr (q_nn l)],by linarith,
    by linarith [mul_nonneg hr (p_nn l)]⟩

theorem convert_full (hb : w.b = gap (x::l)/2) (hr : w.ρ = rho N)
    (hlen : l.length ≤ N) (hw : w.OK 0) (hu : w.c ≤ rate (x::l))
    {a : Bank} (ha : Balanced (w.prices (rate (x::l)) 0 0) a) (hm : 0 < a.m) :
    ∃ b : Bank, Bulk (convertEnd w.ρ (x::l)) a b ∧
      Balanced (.flat (rate (x::l)-w.c)) b ∧ Parked b := by
  have hq := qm_pos (x::l)
  have hρ := hw.rpos
  have em : (change w.ρ x l).m < 0 := by
    simpa [change,minus,suffix,Tariff.eff,Bank.m] using hq
  have ep : 0 < (change w.ρ x l).park := by
    simp [change,minus,suffix,Tariff.eff,Bank.park]
    positivity
  obtain ⟨b,e,hb',hm',_,hp'⟩ :=
    (pair_full hw.rpos.le _ _).exhaust_m (hw.good hu le_rfl) ha (change_eq hb)
      em (by rw [hr];exact change_t hlen _) ep.le
  obtain ⟨c,g,hc,hc₁,hc₂,hc₃⟩ :=
    delete_full (List.cons_ne_nil x l) (hw.good hu le_rfl) (add_zero _) hb'
  have hc' := hc₁.trans hm'
  refine ⟨_,e.seq g,hc.change ?_,hc',hc₂,?_⟩
  · simp [Prices.due,Prices.flat,Coeff.prices,hc',hc₂]
  · rw [hc₃,hp']
    exact add_pos_of_nonneg_of_pos ha.1.2.2.1 (mul_pos (div_pos hm (neg_pos.mpr em)) ep)

end Second
end VASS.Gen
