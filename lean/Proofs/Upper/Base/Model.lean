import Statements.Base
import Proofs.Upper.Descent.Theorem

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


theorem Model.Valid.enlarge {A : Model d} (h : A.Valid s B T) (he : B ≤ M) :
    A.Valid s M T := by
  have h₁ := Nat.mul_le_mul_right s.size (Nat.mul_le_mul_left 5 he)
  refine ⟨h.cols.trans h₁,h.rows.trans h₁,fun j i => (h.coeff _ _).trans he,
    fun j => (h.rhs j).trans he,h.start,h.finish,?_⟩
  intro v t ht hs hv hm
  refine Exec.weaken (h.restore v t ht hs hv (fun i hi =>
    (Nat.mul_le_mul_left t he).trans (hm i hi))) ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))

/-- The lower ranks may have an arbitrary elementary linear model.
They need not have the particular matrix used for a raw visit. -/
def Base (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L T : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph ≤ k →
    ∃ A : Model d, A.Valid (.visit J) (elementary c L) T

namespace Local

variable {P : Sheet d} {n : Fin P.count → ℕ}

theorem plain (hb : 0 < B) (hd : d ≤ B) (h : P.Plain J B)
    (he : P.Equations J.start.stock J.finish.stock n) :
    (code P J.start.stock J.finish.stock n).Valid (visit J) B T := by
  obtain ⟨h₁,_,h₃,h₄,h₅⟩ := h.size
  refine ⟨?_,?_,matrix_fits hb h.size,?_,rfl,rfl,?_⟩
  · change Fintype.card (Vars P) ≤ _
    simp only [Vars,Fintype.card_sum,Fintype.card_fin,size,mul_one]
    omega
  · change Fintype.card (Rows d) + d ≤ _
    simp only [Rows,Fintype.card_sum,Fintype.card_fin,size,mul_one]
    omega
  · intro j
    dsimp only [code]
    rw [exact_data he]
    rcases j with i|i|i
    · rw [rhs,Int.natAbs_natCast];exact h₄ i
    · rw [rhs,Int.natAbs_natCast];exact h₅ i
    · exact h₃ i
  · intro v t ht hs hv _
    rw [size,mul_one,mul_assoc]
    exact h.restore _ _ _ _ (Nat.mul_pos ht ht) (extract he hs) (fun i => hv (.inr (.inr i)))

end Local

theorem of_plain (h : PlainBase k) : Base k := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro d J L T hl hd h hr
  obtain ⟨P,hp⟩ := hc J L hd h hr
  obtain ⟨n,he⟩ := hp.holds
  have hB := (Nat.le_add_right L c).trans (elementary_ge c L)
  exact ⟨_,Local.plain (hl.trans_le hB) (hd.trans hB) hp he⟩

end VASS.Ordinary.Raw.Chain
