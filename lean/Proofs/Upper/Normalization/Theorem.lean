import Proofs.Upper.Normalization.Repeat

namespace VASS.Ordinary.Travel.Pricing.Shorten

namespace Scaling

variable {C E N J q s n j n' j' : ℕ}

variable {X : Type} {N J A U : X → ℕ} {V : ℕ → X → Prop} {x₀ : X}

theorem finish (A U : X → ℕ) (hN : 0 < N x₀)
    (hq : q = multiplier C E (N x₀) (J x₀))
    (rep : ∀ s x, s < limit C E → V s x →
      ∃ y, V (s+1) y ∧ N y = q * N x ∧ J y ≤ J x)
    (step : ∀ s x, s ≤ limit C E → V s x → C * (A x + J x) < N x →
      ∃ y, V s y ∧ J y + C * N y ≤ J x + C * N x ∧
        (N y < N x ∨ (N y = N x ∧ U y < U x)))
    (s : ℕ) (x : X) (hs : s ≤ limit C E) (hv : V s x)
    (h : Credit C E (N x₀) (J x₀) q s (N x) (J x)) :
    ∃ r y, r ≤ limit C E ∧ V r y ∧ E * N y ≤ E * C * A y + q ^ r * N x₀ := by
  by_cases done : E * N x ≤ E * C * A x + q ^ s * N x₀
  · exact ⟨s,x,hs,hv,done⟩
  by_cases hi : q^s * N x₀ < E*C*J x
  · have hr := h.more hN (by rw [hq];exact Nat.succ_pos _) hi
    obtain ⟨y,hy,hn,hj⟩ := rep _ _ hr hv
    exact finish A U hN hq rep step _ _ hr hy (h.repeat hN hq hi hn hj)
  have hn : C * (A x + J x) < N x := by
    by_contra! e
    apply done
    calc
      _ ≤ E * (C * (A x + J x)) := Nat.mul_le_mul_left _ e
      _ = E*C*A x + E*C*J x := by ring
      _ ≤ _ := Nat.add_le_add_left (le_of_not_gt hi) _
  obtain ⟨y,hy,hj,hd⟩ := step _ _ hs hv hn
  have he : N y ≤ N x := hd.elim Nat.le_of_lt (fun e => e.1.le)
  exact finish A U hN hq rep step _ _ hs hy (h.decrease he hj)
termination_by (limit C E - s,N x,U x)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · apply Prod.Lex.right
    rcases hd with hd|⟨hn',hu⟩
    · exact Prod.Lex.left _ _ hd
    · rw [hn']
      exact Prod.Lex.right _ hu

end Scaling

theorem normalization : Normalization := by
  intro X N J A U V C E x₀ q hv rep step
  by_cases hn : N x₀ = 0
  · exact ⟨0,x₀,Nat.zero_le _,hv,by simp [hn]⟩
  exact Scaling.finish A U (Nat.pos_of_ne_zero hn) rfl rep step 0 x₀ (Nat.zero_le _) hv
    (Scaling.start ..)

end VASS.Ordinary.Travel.Pricing.Shorten
