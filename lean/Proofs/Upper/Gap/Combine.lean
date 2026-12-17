import Proofs.Upper.Gap.Model

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

open Model

variable {c : ℕ} {M N : Model d} [DecidableEq M.X] [DecidableEq N.X]

theorem tied (h : FitsGap M s c P R T) (g : FitsGap N r c P R T) (he : s.last = r.first) (i : Fin d) :
    Linear.read (M.glue N (.inr (.inr i))) (Sum.elim M.old N.old) = 0 := by
  rw [between]
  change (M.output M.old i : ℤ) - N.input N.old i = 0
  rw [h.finish,g.start,he,sub_self]

theorem combine (h : FitsGap M s c P R T) (g : FitsGap N r c P R T) (he : s.last = r.first)
    : FitsGap (M.combined N) (s.join r) c P R T := by
  refine ⟨?_,?_,?_,?_,h.start,g.finish,?_⟩
  · change Fintype.card (M.X ⊕ N.X) ≤ _
    rw [Fintype.card_sum,size,mul_add]
    exact Nat.add_le_add h.cols g.cols
  · change Fintype.card (M.R ⊕ N.R ⊕ Fin d) + d ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,size,mul_add]
    have := h.rows
    have := g.rows
    omega
  · change Fits (2^P) (M.glue N)
    rintro (j|j|i) (a|b)
    · exact h.coeff j a
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact g.coeff j b
    · exact one_fits _ _ (Nat.pow_pos (by decide))
    · simp only [glue,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg]
      exact one_fits _ _ (Nat.pow_pos (by decide))
  · change SmallReadings (2^(R+P)) (M.glue N) (Sum.elim M.old N.old)
    rintro (j|j|i)
    · rw [in_left];exact h.rhs _
    · rw [in_right];exact g.rhs _
    · rw [tied h g he];exact Nat.zero_le _
  · intro v hs hv hm
    change ∀ j, Linear.read (M.glue N j) v = Linear.read (M.glue N j) (Sum.elim M.old N.old) at hs
    have h₁ : M.Same (v ∘ Sum.inl) := by
      intro j
      have e := hs (.inl j)
      rw [in_left,in_left] at e
      exact e
    have h₂ : N.Same (v ∘ Sum.inr) := by
      intro j
      have e := hs (.inr (.inl j))
      rw [in_right,in_right] at e
      exact e
    have hm' : M.output (v ∘ Sum.inl) = N.input (v ∘ Sum.inr) := by
      funext i
      have e := hs (.inr (.inr i))
      rw [tied h g he,between] at e
      exact Int.ofNat_inj.mp (sub_eq_zero.mp e)
    have hl := h.restore _ h₁ (fun i => hv (.inl i)) (fun i => hm (.inl i))
    have hr := g.restore _ h₂ (fun i => hv (.inr i)) (fun i => hm (.inr i))
    rw [hm'] at hl
    exact ⟨_,_,_,hl,hr,by rw [size,mul_add]⟩

end Gap

end VASS.Ordinary.Raw.Chain
