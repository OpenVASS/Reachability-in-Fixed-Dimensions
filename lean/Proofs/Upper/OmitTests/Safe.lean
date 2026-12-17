import Proofs.Upper.OmitTests.Mass

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {A B H : ℝ} {F : ℕ}

theorem FreeOrder.restore (h : FreeOrder (T \ R) x p) (he : Preserves p q)
    (hp : Paid R x q) : Paid T x q := by
  intro u hu i hi
  by_cases hm : i ∈ R
  · exact hp _ hu _ hm
  exact (h.replace he).paid _ hu _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)

theorem Paid.isolated (h : Paid T x [v]) : FreeOrder T x [v] := by
  intro i hi
  have h₁ := h.start hi
  have h₂ := h.finish hi
  simp only [expense_cons,expense_nil,Pi.zero_apply,add_zero,variation,List.sum_singleton,Pi.add_apply] at h₂ ⊢
  rcases le_total 0 (v i) with hv|hv
  · rw [abs_of_nonneg hv]
    linarith only [h₁]
  rw [abs_of_nonpos hv]
  linarith only [h₂]

theorem FreeOrder.of_expense (h : ∀ i ∈ T, expense p i ≤ x i) : FreeOrder T x p := by
  intro i hi
  linarith only [h i hi,(abs_le.mp (abs_sum p i)).1]

theorem small_omit (hn : T.Nonempty) (hx : T.card * travel T p ≤ mass T x) :
    ∃ R, R ⊂ T ∧ FreeOrder (T \ R) x p := by
  obtain ⟨i,hi,hm⟩ := mass_max hn x
  have hp : 0 < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hv := le_of_mul_le_mul_left (hx.trans hm) hp
  refine ⟨_,Finset.erase_ssubset hi,FreeOrder.of_expense ?_⟩
  intro j hj
  obtain ⟨hj,he⟩ := Finset.mem_sdiff.mp hj
  have : j = i := Classical.byContradiction fun h => he (Finset.mem_erase.mpr ⟨h,hj⟩)
  subst j
  exact (le_travel hi p).trans hv

theorem Eases.prepend (ht : Eases T (x+p.sum) q n) (hp : Paid T x p)
    (h : ∃ R, R ⊂ T ∧ FreeOrder (T \ R) x p) :
    ∃ k ≤ n+1, Eases T x (p++q) k := by
  obtain ⟨R,hR,hf⟩ := h
  by_cases he : p = []
  · subst p
    simp only [List.sum_nil,add_zero] at ht
    exact ⟨n,Nat.le_succ _,ht⟩
  exact ⟨n+1,le_rfl,.cons he hR hf (hp.sub hR.1) ht⟩

theorem Eases.one (hn : T.Nonempty) (hp : Paid T x p) (hv : T.card * travel T p ≤ mass T x) :
    ∃ n ≤ 1, Eases T x p n := by
  simpa only [List.append_nil] using (Eases.nil _).prepend hp (small_omit hn hv)

end VASS.Linear.Ledger
