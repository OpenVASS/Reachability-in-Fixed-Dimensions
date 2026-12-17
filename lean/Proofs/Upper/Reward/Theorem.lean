import Proofs.Upper.Reward.Estimate

/-! The slope alternative makes a gain of maximum displacement
impossible if both price and stride are a small fraction of it. -/

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

theorem compare (hb : 0 < b) (ha : a.natAbs ≤ L*L+1)
    (h : b*(D : ℤ)-a*x ≤ (toll L : ℤ)*(1+(N : ℤ))) :
    D ≤ (L*L+1)*x.natAbs + toll L*(1+N) := by
  have h₁ : (D : ℤ) ≤ b*(D : ℤ) :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by omega)
  have h₂ : (a*x).natAbs ≤ (L*L+1)*x.natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ ha
  have h₃ : (toll L : ℤ)*(1+(N : ℤ)) = ((toll L*(1+N) : ℕ) : ℤ) := by simp
  omega

theorem impossible {X : ℕ} (hF : L*L+1+2*toll L < F)
    (hx : F*X < D) (hn : 0 < N) (ht : F*N ≤ D)
    (he : D ≤ (L*L+1)*X+toll L*(1+N)) : False := by
  have hf : F ≤ D := (Nat.le_mul_of_pos_right _ hn).trans ht
  have h : F*D ≤ (L*L+1+2*toll L)*D := by
    calc
      F*D ≤ F*((L*L+1)*X+toll L*(1+N)) := Nat.mul_le_mul_left _ he
      _ = (L*L+1)*(F*X)+toll L*(F+F*N) := by ring
      _ ≤ (L*L+1)*D+toll L*(D+D) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hx.le)
          (Nat.mul_le_mul_left _ (Nat.add_le_add hf ht))
      _ = (L*L+1+2*toll L)*D := by ring
  exact (Nat.mul_lt_mul_of_pos_right hF (lt_of_le_of_lt (Nat.zero_le _) hx)).not_ge h

open Bounds

theorem forced_reward : ForcedReward := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₁ := h.mul h
  have h₂ := h₁.add (.const 1)
  have h₃ := h₂.mul h₁
  obtain ⟨c,hc⟩ := (h₂.add ((Within.const 2).mul (h₃.add h₃))).add (.const 1)
  refine ⟨c,?_⟩
  intro d J π i k σ L F hl hv hw hp hσ hg hf hn ht hi
  have hv' : BoundUpdates (unpaid π J.graph) L :=
    fun _ e => hv _ (Price.free_subset _ _ e)
  rcases alternatives _ _ i k σ ((Price.free_length _ _).trans hl) hv' hσ with h|h|h
  · exact .inl h
  · exact .inr h
  obtain ⟨a,b,hb,ha,hb',he⟩ := h
  have hx := estimate hl hv hw hp hσ ha hb' he
  rw [excess,hg] at hx
  have hF : L*L+1+2*toll L < F := le_trans (hc L) hf
  exact (impossible hF hi hn ht (compare hb ha hx)).elim

end VASS.Ordinary.Raw.Reward
