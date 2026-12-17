import Statements.PortJoin
import Proofs.Upper.Reversible.Limited
import Proofs.Upper.Joint.Join

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Chain Linear

variable {D E M N P R' : ℕ}

namespace Chain.Model

variable {A C : Model d} [DecidableEq A.X] [DecidableEq C.X]

theorem Local.tied {a b c : Stocking d}
    (h : A.Local a b P R') (g : C.Local b c Q R') (i : Fin d) :
    Linear.read (A.glue C (.inr (.inr i))) (Sum.elim A.old C.old) = 0 := by
  rw [between]
  change (A.output A.old i : ℤ) - C.input C.old i = 0
  rw [h.finish,g.start,sub_self]

theorem Local.join {a b c : Stocking d}
    (h : A.Local a b P R') (g : C.Local b c Q R') :
    (A.combined C).Local a c (P+Q) R' := by
  refine ⟨?_,?_,?_,?_,h.start,g.finish⟩
  · change Fintype.card (A.X ⊕ C.X) ≤ _
    rw [Fintype.card_sum,mul_add]
    exact Nat.add_le_add h.cols g.cols
  · change Fintype.card (A.R ⊕ C.R ⊕ Fin d) + d ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,mul_add]
    have := h.rows
    have := g.rows
    omega
  · change Fits _ (A.glue C)
    rintro (j|j|i) (a|b)
    · exact (h.coeff j a).trans (Gap.exp_mono (Nat.le_add_right ..))
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (g.coeff j b).trans (Gap.exp_mono (Nat.le_add_left ..))
    · exact one_fits _ _ (Nat.pow_pos (by decide))
    · simp only [glue,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg]
      exact one_fits _ _ (Nat.pow_pos (by decide))
  · change SmallReadings _ (A.glue C) (Sum.elim A.old C.old)
    rintro (j|j|i)
    · rw [in_left];exact (h.rhs _).trans (Gap.exp_mono (by omega))
    · rw [in_right];exact (g.rhs _).trans (Gap.exp_mono (by omega))
    · rw [h.tied g];exact Nat.zero_le _

theorem Realizes.join (h : A.Realizes ⟨G,u,x,y⟩ P R') (g : C.Realizes ⟨G,v,y,z⟩ Q R') :
    (A.combined C).Realizes ⟨G,u++v,x,z⟩ (P+Q) R' := by
  refine ⟨h.1.join g.1,?_⟩
  intro w hs hv
  change ∀ j, Linear.read (A.glue C j) w = Linear.read (A.glue C j) (Sum.elim A.old C.old) at hs
  have h₁ : A.Same (w ∘ Sum.inl) := by
    intro j
    have e := hs (.inl j)
    rw [in_left,in_left] at e
    exact e
  have h₂ : C.Same (w ∘ Sum.inr) := by
    intro j
    have e := hs (.inr (.inl j))
    rw [in_right,in_right] at e
    exact e
  have hm : A.output (w ∘ Sum.inl) = C.input (w ∘ Sum.inr) := by
    funext i
    have e := hs (.inr (.inr i))
    rw [h.1.tied g.1,between] at e
    exact Int.ofNat_inj.mp (sub_eq_zero.mp e)
  obtain ⟨_,hl⟩ := h.2 _ h₁ (fun i => hv (.inl i))
  obtain ⟨_,hr⟩ := g.2 _ h₂ (fun i => hv (.inr i))
  rw [hm] at hl
  exact ⟨_,hl.append hr⟩

end Chain.Model
end VASS.Ordinary.Raw
