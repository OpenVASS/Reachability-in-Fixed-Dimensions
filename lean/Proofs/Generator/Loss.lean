import Proofs.Generator.Fractions

/-!
The two losses are the missed visits at levels L and L+1. A missed read
omits a full ordinary subtree, and deeper omissions add. This gives a
structural version of the two sums in (11). The positivity condition on
the digit in the root rule is important for the stronger estimate (10).
-/

namespace VASS.Gen

inductive Loss : Digits → ℚ → ℚ → Prop
  | none (l) : Loss l 0 0
  | add {l t m u n} : Loss l t m → Loss l u n → Loss l (t+u) (m+n)
  | deeper {l t m} (x) : Loss l t m → Loss (x::l) t m
  | root {x : ℕ} (l) : 0 < x → Loss (x::l) (q l) (p l)

namespace Loss

variable {l : Digits} {t m : ℚ}

theorem many (h : Loss l t m) (n : ℕ) : Loss l (n*t) (n*m) := by
  induction n with
  | zero => simp [none]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ih.add h

def defect (l : Digits) (t m : ℚ) := q l * m - p l * t
def smallDefect (l : Digits) (t m : ℚ) := qm l * m - pm l * t

theorem small_cons (x : ℕ) :
    smallDefect (x::l) t m = smallDefect l t m + x * defect l t m := by
  unfold smallDefect defect
  rw [qm_cons,pm_cons];ring

theorem defect_cons (x : ℕ) :
    defect (x::l) t m = smallDefect (x::l) t m + defect l t m := by
  unfold smallDefect defect
  rw [q_step,p_step];ring

theorem bounds (h : Loss l t m) :
    0 ≤ t ∧ 0 ≤ m ∧ 0 ≤ smallDefect l t m ∧ 0 ≤ defect l t m ∧
    t ≤ qm l * smallDefect l t m ∧ t ≤ q l * defect l t m := by
  induction h with
  | none => simp [smallDefect,defect]
  | @add l t m u n _ _ h g =>
    rw [show smallDefect l (t+u) (m+n) = smallDefect l t m + smallDefect l u n by
      unfold smallDefect;ring,
      show defect l (t+u) (m+n) = defect l t m + defect l u n by unfold defect;ring,
      mul_add,mul_add]
    exact ⟨add_nonneg h.1 g.1,add_nonneg h.2.1 g.2.1,add_nonneg h.2.2.1 g.2.2.1,
      add_nonneg h.2.2.2.1 g.2.2.2.1,add_le_add h.2.2.2.2.1 g.2.2.2.2.1,
      add_le_add h.2.2.2.2.2 g.2.2.2.2.2⟩
  | @deeper l t m x _ ih =>
    obtain ⟨ht,hm,hu,hv,he,hf⟩ := ih
    have hu' : smallDefect l t m ≤ smallDefect (x::l) t m := by
      rw [small_cons]
      exact le_add_of_nonneg_right (by positivity)
    have hv' : defect l t m ≤ defect (x::l) t m := by
      rw [defect_cons]
      exact le_add_of_nonneg_left (hu.trans hu')
    have hq : qm l ≤ qm (x::l) := by
      rw [qm_cons];exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (q_nn _))
    exact ⟨ht,hm,hu.trans hu',hv.trans hv',he.trans
      (mul_le_mul hq hu' hu (qm_pos _).le),hf.trans
      (mul_le_mul (q_grow x l).le hv' hv (q_cons_pos ..).le)⟩
  | @root x l hx =>
    have e : smallDefect (x::l) (q l) (p l) = 1 := by
      rw [small_cons,show defect l (q l) (p l) = 0 by unfold defect; ring]
      simp [smallDefect,det]
    have f : defect (x::l) (q l) (p l) = 1 := det_tail x l
    rw [e,f,mul_one,mul_one]
    refine ⟨q_nn _,p_nn _,zero_le_one,zero_le_one,?_,(q_grow ..).le⟩
    rw [qm_cons]
    have hx' : (1:ℚ) ≤ x := by exact_mod_cast hx
    linarith [mul_le_mul_of_nonneg_right hx' (q_nn l),qm_pos l]

theorem smaller (h : Loss l t m) : smallDefect l t m ≤ defect l t m := by
  induction h with
  | none => simp [smallDefect,defect]
  | add _ _ h g =>
    unfold smallDefect defect at *
    linarith
  | deeper _ h _ =>
    rw [defect_cons]
    exact le_add_of_nonneg_right h.bounds.2.2.2.1
  | @root x l _ =>
    rw [defect_cons]
    unfold defect; linarith

theorem suffix {x : ℕ} (h : Loss (x::l) t m) : t ≤ q l * defect (x::l) t m := by
  have aux {a : Digits} {u v : ℚ} (e : Loss a u v) :
      ∀ y s, a = y::s → u ≤ q s * defect a u v := by
    induction e with
    | none => intro _ _ _; simp [defect]
    | add _ _ ih ih' =>
      intro y s he
      have h := ih y s he
      have h' := ih' y s he
      unfold defect at *
      linarith
    | @deeper s _ _ i h _ =>
      rintro y s hs
      obtain ⟨rfl,rfl⟩ := List.cons.inj hs
      rw [defect_cons,mul_add]
      linarith [h.bounds.2.2.2.2.2,mul_nonneg (q_nn s) (Loss.deeper i h).bounds.2.2.1]
    | @root i s _ =>
      intro y r he
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      rw [defect,det_tail,mul_one]
  exact aux h x l rfl

end Loss

/-- Feasible visit counts relative to a full traversal. -/
structure Visits (l : Digits) (Q P T M : ℚ) : Prop where
  t : 0 ≤ T
  m : 0 ≤ M
  loss : Loss l (Q-T) (P-M)

abbrev Ordinary (l : Digits) := Visits l (q l) (p l)
abbrev Minus (l : Digits) := Visits l (qm l) (pm l)

namespace Visits

variable {l : Digits} {Q P T M : ℚ}

theorem le (h : Visits l Q P T M) : T ≤ Q := sub_nonneg.mp h.loss.bounds.1
theorem m_le (h : Visits l Q P T M) : M ≤ P := sub_nonneg.mp h.loss.bounds.2.1

theorem full (ht : 0 ≤ Q) (hm : 0 ≤ P) : Visits l Q P Q P :=
  ⟨ht,hm,by simpa only [sub_self] using (Loss.none l)⟩

theorem ordinary {l : Digits} (hl : l ≠ []) (h : Ordinary l T M) : M ≤ rate l * T := by
  have e := h.loss.bounds.2.2.2.1
  unfold Loss.defect at e
  unfold rate
  rw [div_mul_eq_mul_div,le_div_iff₀ (q_pos hl)]
  linarith

theorem strong {l : Digits} (hl : l ≠ []) (h : Ordinary l T M) :
    gap l * (q l - T) ≤ rate l*T - M := by
  have e := h.loss.bounds.2.2.2.2.1
  have g := mul_le_mul_of_nonneg_left h.loss.smaller (qm_pos l).le
  have j := e.trans g
  unfold Loss.defect at j
  have hp := q_pos hl
  have hm := qm_pos l
  unfold gap rate
  field_simp
  linarith

theorem strong_suffix {x : ℕ} (h : Ordinary (x::l) T M) :
    q (x::l) - T ≤ q (x::l) * q l * (rate (x::l) * T - M) := by
  have e := h.loss.suffix
  have hq := q_cons_pos x l
  unfold Loss.defect at e
  calc
    _ ≤ _ := e
    _ = _ := by unfold rate;field_simp;ring

theorem minus {l : Digits} (hl : l ≠ []) (h : Minus l T M) :
    M - rate l*T ≤ gap l*T - 2/q l := by
  have e := h.loss.bounds.2.2.2.2.1
  have j := e.trans (mul_le_mul_of_nonneg_left h.loss.smaller (qm_pos l).le)
  unfold Loss.defect at j
  have hd := congrArg (fun z : ℚ => qm l * z) (det l)
  have hp := q_pos hl
  have hm := qm_pos l
  unfold gap rate
  field_simp
  dsimp only at hd
  linarith

theorem suffix {x : ℕ} (h : Ordinary l T M) :
    M - rate (x::l)*T ≤ 1/q (x::l) := by
  have hq := q_cons_pos x l
  have hv := (Loss.deeper x h.loss).bounds.2.2.2.1
  unfold Loss.defect at hv
  unfold rate
  field_simp
  linarith [det_tail x l]

end Visits
end VASS.Gen
