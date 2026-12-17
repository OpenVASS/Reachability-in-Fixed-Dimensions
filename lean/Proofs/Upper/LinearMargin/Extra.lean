import Proofs.Upper.Reversible.Theorem
import Statements.LinearMargin

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


variable {P R Q : ℕ} {A F : Model d} {H : Type} [Fintype H]

namespace Model

def extra (A : Model d) (z : H → ℕ) : Model d where
  X := A.X ⊕ H
  R := A.R
  finX := inferInstance
  finR := A.finR
  row j := Sum.elim (A.row j) 0
  old := Sum.elim A.old z
  left i := .inl (A.left i)
  right i := .inl (A.right i)

theorem extra_read (A : Model d) (z : H → ℕ) (j : A.R) (w : A.X ⊕ H → ℕ) :
    Linear.read ((A.extra z).row j) w = Linear.read (A.row j) (w ∘ Sum.inl) := by
  change Linear.read (Sum.elim (A.row j) (0 : H → ℤ)) w = _
  rw [read_pair,read_nil,add_zero]

theorem extra_sound {z : H → ℕ} {w : A.X ⊕ H → ℕ} (he : (A.extra z).Same w) :
    A.Same (w ∘ Sum.inl) := by
  intro j
  have h := he j
  rw [extra_read,extra_read] at h
  exact h

theorem Local.extra (h : A.Local x y P R) (z : H → ℕ) (hn : Fintype.card H ≤ 5*Q) :
    (A.extra z).Local x y (P+Q) R := by
  refine ⟨?_,?_,?_,?_,h.start,h.finish⟩
  · change Fintype.card (A.X ⊕ H) ≤ _
    rw [Fintype.card_sum,mul_add]
    exact Nat.add_le_add h.cols hn
  · exact h.rows.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  · rintro j (i|i)
    · exact (h.coeff j i).trans (Gap.exp_mono (by omega))
    · exact Nat.zero_le _
  · intro j
    rw [extra_read]
    exact (h.rhs j).trans (Gap.exp_mono (by omega))

end Model

theorem Local.shape {P : Sheet d} {n : Fin P.count → ℕ}
    (hb : 0 < B) (hd : d ≤ B) (h : P.Size B) (he : P.Equations x y n) (R : ℕ) :
    (Local.code P x y n).Local x y B R := by
  have ha := Local.matrix_fits hb h
  obtain ⟨h₁,_,h₃,h₄,h₅⟩ := h
  refine ⟨?_,?_,fun i j => (ha i j).trans (Gap.exp _),?_,rfl,rfl⟩
  · change Fintype.card (Local.Vars P) ≤ _
    simp only [Local.Vars,Fintype.card_sum,Fintype.card_fin]
    omega
  · change Fintype.card (Local.Rows d) + d ≤ _
    simp only [Local.Rows,Fintype.card_sum,Fintype.card_fin]
    omega
  · intro j
    dsimp only [Local.code]
    rw [Local.exact_data he]
    apply le_trans _ ((Nat.le_add_left B R).trans (Gap.exp _))
    rcases j with i|i|i
    · rw [Local.rhs,Int.natAbs_natCast];exact h₄ i
    · rw [Local.rhs,Int.natAbs_natCast];exact h₅ i
    · exact h₃ i

end VASS.Ordinary.Raw.Chain
