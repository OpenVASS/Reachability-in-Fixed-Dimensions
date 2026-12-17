import Proofs.Generator.HigherPrice

/-! Lemma 15. Nonzero lower digits provide extra incoming slack. When
they are all zero, the number of unspent argument tokens controls the
outgoing fraction. -/

namespace VASS.Gen.Higher

theorem low_mono {i j : ℕ} (h : i ≤ j) (l : Digits) :
    low (i::l) ≤ low (j::l) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [low_next];exact ih.trans (low_rate (List.cons_ne_nil _ _))

namespace Context

variable (c : Context)

theorem clean_exit {m z : ℕ} (e : z+m = c.z) :
    price (blank c.n ++ (c.κ+m)::c.s) 0 z ≤ c.V := by
  cases z with
  | zero =>
    rw [show c.κ+m = c.z+c.κ by omega,c.new_price]
  | succ z =>
    refine (price_rate (by simp) _ _).trans ((rate_prefix _ (List.cons_ne_nil _ _)).trans ?_)
    rw [← low_next,← c.new_low]
    exact low_mono (by omega) _

theorem old_rate : rate (blank (c.n+1) ++ c.old) = c.J + c.δ := by
  rw [rate_eq (by simp [old]),c.old_low,c.old_gap]

theorem old_extra {p : Digits} (hp : p.length = c.n+1) (h : ℕ)
    (e : p ≠ blank (c.n+1) ∨ 0 < h) :
    c.π₀ + c.δ/4 ≤ price (p ++ c.old) h c.z := by
  by_cases he : p = blank (c.n+1)
  · rw [he,← c.old_price,← c.old_gap]
    exact price_large (by simp [old]) (e.resolve_left (not_not.mpr he)) _
  · refine le_trans ?_ (price_low (by simp [old]) _ _)
    have hle := positive_prefix p c.old (List.cons_ne_nil _ _) (by rwa [hp])
    rw [hp,c.old_rate] at hle
    unfold π₀
    linarith [c.δ_pos,mul_le_mul_of_nonneg_right (theta_le c.z) c.δ_pos.le]

theorem extra {a : Digits} {y h m z : ℕ} (ha : a.length = c.n) (e : z+m = c.z) :
    ∃ r : ℚ, 0 ≤ r ∧ c.π₀ + r ≤ price (a ++ y::c.old) h c.z ∧
      price (a ++ (y+c.κ+m)::c.s) h z ≤ c.V+r := by
  have hp : (a++[y]).length = c.n+1 := by simp [ha]
  by_cases h₁ : a++[y] ≠ blank (c.n+1) ∨ 0 < h
  · have hin := c.old_extra hp h h₁
    simp only [List.append_assoc,List.singleton_append] at hin
    refine ⟨_,div_nonneg c.δ_pos.le (by norm_num),hin,?_⟩
    have hl := List.cons_ne_nil c.x c.l
    refine (price_rate (by simp) _ _).trans ((rate_prefix _ (List.cons_ne_nil _ _)).trans
      ((rate_cons_le _ hl).trans ?_))
    change c.J ≤ c.V+c.δ/4
    unfold V
    linarith [c.ε_small]
  · push Not at h₁
    obtain ⟨ht,hh⟩ := h₁
    have hh' : h = 0 := by omega
    rw [blank_snoc] at ht
    obtain ⟨rfl,hy⟩ := List.append_inj ht (ha.trans (blank_length _).symm)
    have hy' : y = 0 := List.cons.inj hy |>.1
    rw [hh',hy',Nat.zero_add]
    refine ⟨0,le_rfl,?_,by rw [add_zero];exact c.clean_exit e⟩
    rw [add_zero,← c.old_price,blank_snoc,List.append_assoc,List.singleton_append]

theorem enter {a : Bank} (ha : a.OK) :
    (Prices.flat c.π₀).slack a ≤ c.prices.slack a := by
  have h : c.J ≤ c.π₀ := le_add_of_nonneg_right (mul_nonneg (theta_nn _) c.δ_pos.le)
  exact Prices.mono (P := .flat c.π₀) (Q := c.prices) le_rfl h
    ((sub_le_self c.J c.ε_pos.le).trans h) ha

theorem leave {a : Bank} (ha : a.OK) :
    c.prices.slack a ≤ (Prices.flat c.V).slack a := by
  have hv : c.V ≤ c.J := sub_le_self _ c.ε_pos.le
  exact Prices.mono (P := c.prices) (Q := .flat c.V)
    (hv.trans (le_add_of_nonneg_right (mul_nonneg (theta_nn _) c.δ_pos.le))) hv le_rfl ha

theorem preserve {a b : Bank} {p : Digits} {y h m z : ℕ}
    (hp : p.length = c.n) (e : z+m = c.z)
    (hs : b.scale ≤ a.scale) (hb : b.OK)
    (sha : (Prices.flat c.π₀).slack a ≤ (Prices.flat c.V).slack b)
    (ha : Valid (p ++ y::c.old) h c.z a) :
    Valid (p ++ (y+c.κ+m)::c.s) h z b := by
  obtain ⟨r,hr,hin,hout⟩ := c.extra (y := y) (h := h) hp e
  have hh := ha.2
  refine ⟨hb,?_⟩
  rw [Prices.flat_slack] at hh ⊢
  rw [Prices.flat_slack,Prices.flat_slack] at sha
  linarith [mul_le_mul_of_nonneg_right hin ha.1.scale_nn,
    mul_le_mul_of_nonneg_right hout hb.scale_nn,mul_le_mul_of_nonneg_left hs hr]

end Context
end VASS.Gen.Higher
