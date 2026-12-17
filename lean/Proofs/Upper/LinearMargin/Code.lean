import Proofs.Upper.LinearMargin.Ratios
import Proofs.Upper.LinearMargin.Extra

namespace VASS.Ordinary.Raw.Interior

open Chain Reversible Rounding Linear

variable {d k b m q D M L N B R H U Z : ℕ} {J : Journey d} {G : List (Arc d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {p : Raw.Price d} {P : Sheet d} {x y : Stocking d}

theorem check (v : Vars P → ℕ) :
    (∀ i, rhs P b i ≤ Linear.read (matrix P k U i) v) ↔
    Ratios k b U (v (.inr ())) (Local.counts (v ∘ Sum.inl)) := by
  constructor
  · intro h
    refine ⟨?_,fun i => ?_,fun i => ?_⟩
    · have he := h (.inl ())
      rw [rhs,read_min] at he
      exact Int.ofNat_le.mp he
    · have he := h (.inr (.inl i))
      rw [rhs,read_low] at he
      exact Int.ofNat_le.mp (by rw [Int.natCast_mul];exact sub_nonneg.mp he)
    · have he := h (.inr (.inr i))
      rw [rhs,read_high] at he
      exact Int.ofNat_le.mp (by rw [Int.natCast_mul];exact sub_nonneg.mp he)
  · rintro ⟨h₀,h₁,h₂⟩ (_|i|i)
    · rw [rhs,read_min]
      exact Int.ofNat_le.mpr h₀
    · rw [rhs,read_low]
      exact sub_nonneg.mpr (by rw [← Int.natCast_mul];exact Int.ofNat_le.mpr (h₁ i))
    · rw [rhs,read_high]
      exact sub_nonneg.mpr (by rw [← Int.natCast_mul];exact Int.ofNat_le.mpr (h₂ i))

def costRows (k b U : ℕ) := 1+k+low k+U+minimum b

theorem fits (P : Sheet d) (k b U : ℕ) :
    Fits (2^(costRows k b U)) (matrix P k U) := by
  have h := Gap.exp (costRows k b U)
  have hl : low k ≤ 2^(costRows k b U) := le_trans (by unfold costRows;omega) h
  have hu : U ≤ 2^(costRows k b U) := le_trans (by unfold costRows;omega) h
  rintro (_|i|i) (j|j)
  · exact Nat.zero_le _
  · exact Nat.pow_pos (by decide)
  · exact one_fits _ _ (Nat.pow_pos (by decide))
  · simpa only [matrix,Sum.elim_inr,Int.natAbs_neg,Int.natAbs_natCast] using hl
  · simp only [matrix,Sum.elim_inl,Pi.neg_apply,Int.natAbs_neg]
    exact one_fits _ _ (Nat.pow_pos (by decide))
  · exact (Int.natAbs_natCast U).le.trans hu

theorem constants (P : Sheet d) (k b U R : ℕ) :
    ∀ i, (rhs P b i).natAbs ≤ 2^(R+costRows k b U) := by
  rintro (_|i)
  · rw [rhs,Int.natAbs_natCast]
    exact le_trans (by unfold costRows;omega) (Gap.exp _)
  · exact Nat.zero_le _

variable {n : Fin P.count → ℕ}

def code (P : Sheet d) (x y : Stocking d) (n : Fin P.count → ℕ) (q k b U : ℕ) :=
  ((Local.code P x y n).extra (fun _ : Unit => q)).impose (matrix P k U) (rhs P b)

theorem shape (hb : 0 < B) (hd : d ≤ B) (hc : P.count ≤ k)
    (hs : P.Size B) (he : P.Equations x y n) (hr : Ratios k b U q n) (R : ℕ) :
    (code P x y n q k b U).Local x y (B+1+costRows k b U) R := by
  let A := (Local.code P x y n).extra (fun _ : Unit => q)
  have ha : A.Local x y (B+1) R := (Local.shape hb hd hs he R).extra _ (by simp)
  have h₁ : ∀ i, rhs P b i ≤ Linear.read (matrix P k U i) A.old :=
    (check A.old).mpr hr
  have h₂ : Fintype.card (Rows P) ≤ 5*costRows k b U := by
    simp only [Rows,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    unfold costRows
    omega
  exact ha.impose h₁ h₂ (fits P k b U) (constants P k b U R)

end VASS.Ordinary.Raw.Interior
