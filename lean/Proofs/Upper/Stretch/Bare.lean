import Statements.Stretch
import Proofs.Upper.Joint.Join
import Proofs.Upper.Joint.Bridge

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear
open scoped Classical
noncomputable section

variable {d M R N D E : ℕ} {x y : Stocking d} {s t : Chain d} {A B : Model d}

namespace Stretch

structure Bare (s : Chain d) (M R N : ℕ) (A : Model d) : Prop where
  cols : Fintype.card A.X ≤ 5*M*s.size
  rows : Fintype.card A.R + d ≤ 5*M*s.size
  coeff : Fits (2^M) A.row
  rhs : SmallReadings (2^(R+M)) A.row A.old
  first : A.input A.old = s.first
  last : A.output A.old = s.last
  restore : ∀ v, A.Same v → Bounded (portLimit R) v →
    s.Exec (A.input v) (A.output v) (N*s.size)

theorem join (h : Bare s M R N A) (g : Bare t M R N B) (he : s.last = t.first) :
    Bare (s.join t) M R N (A.combined B) := by
  have hz (i) :
      read (A.glue B (.inr (.inr i))) (Sum.elim A.old B.old) = 0 := by
    rw [Model.between]
    change (A.output A.old i : ℤ) - B.input B.old i = 0
    rw [h.last,g.first,he,sub_self]
  have hp : 0 < 2^M := Nat.pow_pos (by decide)
  refine ⟨?_,?_,?_,?_,h.first,g.last,?_⟩
  · change Fintype.card (A.X ⊕ B.X) ≤ _
    rw [Fintype.card_sum,Chain.size,mul_add]
    exact Nat.add_le_add h.cols g.cols
  · change Fintype.card (A.R ⊕ B.R ⊕ Fin d) + d ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Chain.size,mul_add]
    have := h.rows
    have := g.rows
    omega
  · change Fits _ (A.glue B)
    rintro (j|j|i) (a|b)
    · exact h.coeff _ _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact g.coeff _ _
    · exact one_fits (A.right i) a hp
    · simp only [Model.glue,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg]
      exact one_fits _ _ hp
  · change SmallReadings _ (A.glue B) (Sum.elim A.old B.old)
    rintro (j|j|i)
    · rw [Model.in_left];exact h.rhs _
    · rw [Model.in_right];exact g.rhs _
    · rw [hz];exact Nat.zero_le _
  · intro v hv hb
    change ∀ j, read (A.glue B j) v = read (A.glue B j) (Sum.elim A.old B.old) at hv
    have h₁ : A.Same (v ∘ Sum.inl) := by
      intro j
      have e := hv (.inl j)
      rw [Model.in_left,Model.in_left] at e
      exact e
    have h₂ : B.Same (v ∘ Sum.inr) := by
      intro j
      have e := hv (.inr (.inl j))
      rw [Model.in_right,Model.in_right] at e
      exact e
    have hm : A.output (v ∘ Sum.inl) = B.input (v ∘ Sum.inr) := by
      funext i
      have e := hv (.inr (.inr i))
      rw [hz,Model.between] at e
      exact Int.ofNat_inj.mp (sub_eq_zero.mp e)
    have hl := h.restore _ h₁ (fun i => hb (.inl i))
    have hr := g.restore _ h₂ (fun i => hb (.inr i))
    rw [hm] at hl
    exact ⟨_,_,_,hl,hr,by rw [Chain.size,mul_add]⟩

theorem bare (hd : d ≤ M) (hn : 0 < N) (h : LowData M R N s) : ∃ A, Bare s M R N A := by
  induction s with
  | visit J =>
    obtain ⟨A,ha⟩ := h
    refine ⟨A,?_,?_,ha.coeff,ha.rhs,ha.start,ha.finish,?_⟩
    · simpa [Chain.size] using ha.cols
    · simpa [Chain.size] using ha.rows
    · rw [Chain.size,mul_one]
      exact ha.restore
  | join s t ih ig =>
    obtain ⟨he,hs,ht⟩ := h
    obtain ⟨A,ha⟩ := ih hs
    obtain ⟨B,hb⟩ := ig ht
    exact ⟨_,join ha hb he⟩
  | bridge x y =>
    refine ⟨edge x y,?_,?_,?_,?_,rfl,rfl,?_⟩
    · simp [edge,Chain.size];omega
    · simp [edge,Chain.size];omega
    · change Fits _ (fun i => Sum.elim (-one i) (one i) : Fin d → Fin d ⊕ Fin d → ℤ)
      rintro i (j|j)
      · simp only [Sum.elim_inl,Pi.neg_apply,Int.natAbs_neg]
        exact one_fits i j (Nat.pow_pos (by decide))
      · exact one_fits i j (Nat.pow_pos (by decide))
    · intro i
      dsimp only [edge]
      rw [read_edge]
      exact h i
    · intro v hv _
      refine ⟨by rw [Chain.size,mul_one];exact hn,fun i => ?_⟩
      have he := hv i
      dsimp only [edge] at he
      rw [read_edge,read_edge] at he
      exact he

end Stretch
end
end VASS.Ordinary.Raw.Terminal
