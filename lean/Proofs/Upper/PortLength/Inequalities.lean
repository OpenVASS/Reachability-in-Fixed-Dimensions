import Statements.PortTest
import Proofs.Upper.Gap.Estimates
import Proofs.Upper.Joint.Model

/-! Impose linear comparisons on the local equations using one
slack per comparison. No bound on the original slack is needed. -/

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


variable {P R Q : ℕ} {A F : Model d} {H : Type} [Fintype H]

namespace Model

variable (A) [DecidableEq H] (U : H → A.X → ℤ) (b : H → ℤ)

def compareRow : A.R ⊕ H → A.X ⊕ H → ℤ
  | .inl j => Sum.elim (A.row j) 0
  | .inr i => Sum.elim (U i) (-one i)

def impose : Model d where
  X := A.X ⊕ H
  R := A.R ⊕ H
  finX := inferInstance
  finR := inferInstance
  row := A.compareRow U
  old := Sum.elim A.old (fun i => (Linear.read (U i) A.old - b i).toNat)
  left i := .inl (A.left i)
  right i := .inl (A.right i)

theorem usual (w : A.X ⊕ H → ℕ) (j : A.R) :
    Linear.read (A.compareRow U (.inl j)) w = Linear.read (A.row j) (w ∘ Sum.inl) := by
  rw [compareRow,read_pair,read_nil,add_zero]

theorem comparison (w : A.X ⊕ H → ℕ) (i : H) :
    Linear.read (A.compareRow U (.inr i)) w =
      Linear.read (U i) (w ∘ Sum.inl) - w (.inr i) := by
  rw [compareRow,read_pair,read_neg,read_one,sub_eq_add_neg]
  rfl

variable {A U b}

theorem prescribed (he : ∀ i, b i ≤ Linear.read (U i) A.old) (i) :
    Linear.read (A.compareRow U (.inr i)) (A.impose U b).old = b i := by
  rw [comparison]
  change Linear.read (U i) A.old - ((Linear.read (U i) A.old - b i).toNat : ℤ) = b i
  have := he i
  omega

theorem impose_sound (he : ∀ i, b i ≤ Linear.read (U i) A.old)
    {w : A.X ⊕ H → ℕ} (hw : (A.impose U b).Same w) :
    A.Same (w ∘ Sum.inl) ∧ ∀ i, b i ≤ Linear.read (U i) (w ∘ Sum.inl) := by
  change ∀ j, Linear.read (A.compareRow U j) w =
    Linear.read (A.compareRow U j) (A.impose U b).old at hw
  constructor
  · intro j
    have h := hw (.inl j)
    rw [usual,usual] at h
    exact h
  · intro i
    have h := hw (.inr i)
    rw [comparison,prescribed he] at h
    omega

theorem Local.impose (h : A.Local x y P R) (he : ∀ i, b i ≤ Linear.read (U i) A.old)
    (hn : Fintype.card H ≤ 5*Q) (hc : Fits (2^Q) U) (hb : ∀ i, (b i).natAbs ≤ 2^(R+Q)) :
    (A.impose U b).Local x y (P+Q) R := by
  refine ⟨?_,?_,?_,?_,h.start,h.finish⟩
  · change Fintype.card (A.X ⊕ H) ≤ _
    rw [Fintype.card_sum,mul_add]
    exact Nat.add_le_add h.cols hn
  · change Fintype.card (A.R ⊕ H) + d ≤ _
    rw [Fintype.card_sum,mul_add]
    have := h.rows
    omega
  · change Fits _ (A.compareRow U)
    rintro (j|i) (a|q)
    · exact (h.coeff j a).trans (Gap.exp_mono (Nat.le_add_right ..))
    · exact Nat.zero_le _
    · exact (hc i a).trans (Gap.exp_mono (Nat.le_add_left ..))
    · simp only [compareRow,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg]
      exact one_fits _ _ (Nat.pow_pos (by decide))
  · change SmallReadings _ (A.compareRow U) (A.impose U b).old
    rintro (j|i)
    · rw [usual]
      exact (h.rhs j).trans (Gap.exp_mono (by omega))
    · rw [prescribed he]
      exact (hb i).trans (Gap.exp_mono (by omega))

end Model
end VASS.Ordinary.Raw.Chain
