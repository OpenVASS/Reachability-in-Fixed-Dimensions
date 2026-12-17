import Proofs.Upper.Ordered.Tests

/-! Every visit receives a nonzero restriction. Coordinatewise order
comes from the probes at the internal stocks. -/

namespace VASS.Linear.Ordered

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {L : J → I → ℤ} {O : T → I → ℤ} {μ : J → ℤ} {α : I → ℕ} {β : T → ℕ}
    {w : I → ℝ} {d s c : ℕ} {P : Interval d s c} {F : Frame J d s} {R' : ℝ}

theorem Tests.cycle_charge (h : Tests L O w P F R') (hc : Certificate L O μ α β)
    (k : Fin s) (a : Fin c) : 0 ≤ charge (row μ (F k)) (P.column k a) := by
  have he : 0 ≤ evaluate (row μ (F k)) (liftRow (P.column k a)) := by
    rw [row_value]
    exact (h.count k a).nonnegative hc
  rw [evaluate_lift] at he
  exact_mod_cast he

theorem Tests.mono (h : Tests L O w P F R') (hc : Certificate L O μ α β)
    (k l : Fin s) (he : Next k l) (i : Fin d) :
    row μ (F k) i ≤ row μ (F l) i := by
  have hg := (h.internal k l he i).nonnegative hc
  rw [← entry_jump,sub_nonneg] at hg
  exact_mod_cast hg

theorem Tests.report (h : Tests L O w P F R') (hc : Certificate L O μ α β)
    {B M : ℕ} (hm : ∀ j, (μ j).natAbs ≤ B) (hb : Bounded B β) (hf : ∀ k, Fits M (F k))
    {R : ℝ} (hr : 0 ≤ R) (hr' : 0 ≤ R') (hw : Approximate L O w R) :
    Report P (fun k => row μ (F k)) (priceSize (Fintype.card J) B M)
      (priceReading (Fintype.card J) (Fintype.card T) B R R') := by
  refine ⟨fun k => row_bound hm (hf k),?_,h.cycle_charge hc,h.mono hc,?_,?_,?_⟩
  · intro k
    obtain ⟨z,hz,x,hx,he⟩ := h.defect k
    refine ⟨z,hz,?_⟩
    rw [row_value]
    exact (hx.pos hc he).ne'
  · intro k
    rw [row_value]
    exact (h.entry k).bound hc hm hb hr hw
  · intro k
    constructor
    · rw [evaluate_gain]
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (h.copies k a) (by exact_mod_cast h.cycle_charge hc k a)
    · rw [row_value]
      exact (h.load k).upper hc hm hb hr hr' hw
  · intro k l he
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg _ (h.stocks l i)
      rw [Pi.sub_apply]
      exact_mod_cast (sub_nonneg.mpr (h.mono hc k l he i))
    · rw [row_jump,row_value]
      exact (h.change k l he).upper hc hm hb hr hr' hw

theorem alternative : Alternative := by
  intro I J T _ _ _ d s c L O w P F M R R' hM hl ho hf hr hr' hw h a r t B
  rcases strict_alternative L O M hM hl ho with he | ⟨μ,α,β,hc,hm,_,hb⟩
  · exact .inl he
  · exact .inr ⟨_,h.report hc hm hb hf hr hr' hw⟩

end VASS.Linear.Ordered
