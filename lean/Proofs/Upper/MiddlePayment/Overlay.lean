import Proofs.Upper.MiddlePayment.Theorem

/-! Spend any separate reserve on the pooled sections, keeping the
retained prefix unchanged. The surplus has its own stock tests, and
only the combined entrance is tested on the final suffix. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Middle

variable {a₀ a₁ b₀ b₁ : List (Stock d)} {h : Stock d}



variable {e : List (Stock d)}

theorem overlay (hm : Middle f C T ds es x h w a₀ b₀ p q r s t a₁ b₁)
    (he : Paid T (y-x) u) (hu : Together (a₁++b₁) u e)
    (hh : ∀ i ∈ T, h i ≤ (y+(w++a₀++b₀++p++q++u).sum) i) :
    Paid T y (w++e++t) ∧ Preserves (w++a₀++b₀++p++q++u++s) (w++e++t) := by
  have hy (i) (hi : i ∈ T) : x i ≤ y i := by
    have hl := he.start hi
    rw [Pi.sub_apply] at hl
    exact sub_nonneg.mp hl
  have hz (i) (hi : i ∈ T) : x i ≤ (y+u.sum) i := by
    have hl := he.finish hi
    rw [Pi.add_apply,Pi.sub_apply] at hl
    rw [Pi.add_apply]
    linarith only [hl]
  have hlast := (hm.finish _ hz (by
    intro i hi
    rw [add_right_comm,add_assoc]
    simpa only [List.sum_append] using hh i hi)).last
  constructor
  · have hn := hm.paid
    rw [List.append_assoc] at hn
    have hp := hu.paid hn.last he
    have hx : x+w.sum+(y-x) = y+w.sum := by
      rw [add_right_comm,add_comm x,sub_add_cancel]
    rw [hx] at hp
    apply ((hn.first.mono hy).append hp).append
    have ht : y+(w++e).sum = y+u.sum+(w++a₁++b₁).sum := by
      rw [List.sum_append,hu.total]
      simp only [List.sum_append]
      ac_rfl
    rw [ht]
    exact hlast
  apply Preserves.trans (q := (w++a₀++b₀++p++q++s)++u)
  · constructor
    · simp only [List.sum_append]
      ac_rfl
    simp only [expense_append]
    exact le_of_eq (by ac_rfl)
  apply (hm.account.append (Preserves.refl u)).trans
  apply Preserves.trans (q := w++((a₁++b₁)++u)++t)
  · constructor
    · simp only [List.sum_append]
      ac_rfl
    simp only [expense_append]
    exact le_of_eq (by ac_rfl)
  exact ((Preserves.refl w).append hu.preserves).append (Preserves.refl t)

theorem pool (hm : Middle f C T ds es x h w a₀ b₀ p q r s t a₁ b₁)
    (ht : Assigned f C vs t) (hu : Assigned f C (ds++es) u)
    (he : Paid T (y-x) u)
    (hh : ∀ i ∈ T, h i ≤ (y+(w++a₀++b₀++p++q++u).sum) i) :
    ∃ m, Assigned f C (ds++es++vs) m ∧ Paid T y (w++m) ∧
      Preserves (w++a₀++b₀++p++q++u++s) (w++m) := by
  obtain ⟨e,h₁,h₂⟩ := (hm.supply.append hm.payment).add hu
  obtain ⟨hp,hp'⟩ := hm.overlay he h₁ hh
  rw [List.append_assoc] at hp
  rw [List.append_assoc w e] at hp'
  exact ⟨_,h₂.append ht,hp,hp'⟩

theorem reserve (hR : ∀ i ∈ R, x i ≤ y i) (hz : ∀ v ∈ u, ∀ i ∈ R, v i = 0)
    (ho : Paid (T \ R) (y-x) u) : Paid T (y-x) u := by
  intro a ha i hi
  by_cases hr : i ∈ R
  · have hs : a.sum i = 0 := by
      have h₀ : ∀ v ∈ a, v i = 0 := fun v hv => hz v (ha.subset hv) _ hr
      clear ha
      induction a with
      | nil => simp
      | cons v a ih =>
        rw [List.sum_cons,Pi.add_apply,h₀ _ List.mem_cons_self,zero_add]
        exact ih (fun _ hv => h₀ _ (List.mem_cons_of_mem _ hv))
    rw [Pi.sub_apply,hs,add_zero]
    exact sub_nonneg.mpr (hR i hr)
  exact ho _ ha _ (Finset.mem_sdiff.mpr ⟨hi,hr⟩)

end Middle
end VASS.Linear.Ledger
