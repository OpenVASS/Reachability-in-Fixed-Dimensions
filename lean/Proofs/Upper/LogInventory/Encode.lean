import Proofs.Upper.LogInventory.Rows

namespace VASS.Ordinary.Raw.Logarithmic

open Rounding Chain
variable {d k b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

open Linear

variable {C : Fin P.count → List (Arc d)} {n : Fin P.count → ℕ}
    {X Y : Stocking d}

theorem fits (hc : single C ≤ k) (h₀ : 0 < M) (hk : k ≤ M) (hu : U ≤ M) :
    Fits M (rows P S C U) := by
  have h₁ (l j : Fin d) : (times U l j).natAbs ≤ M := by
    unfold times one
    split <;> simp [hu]
  have h₂ (j) : (weights C j).natAbs ≤ M := by
    rw [weights,Int.natAbs_natCast]
    exact (Finset.single_le_sum (f := fun t => (C t).length) (fun t _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans (hc.trans hk)
  rintro (j|l)
  · exact fun _ => one_fits _ _ h₀
  rintro ((t|t)|(t|t)|t) <;>
    simp only [rows,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg,Pi.zero_apply] <;>
    first | exact h₁ _ _ | exact Nat.zero_le _ | exact h₂ _

theorem rhs_bound (j : Rows P S) :
    (rhs P S k b U R j).natAbs ≤ 2^(R+size B k b U) := by
  rcases j with j|j
  · have h : R+1 ≤ 2^R := Nat.lt_two_pow_self
    have h₁ : rate k b U ≤ size B k b U := by unfold size;omega
    rw [rhs,← Int.natCast_one,← Int.natCast_add,← Int.natCast_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul h (h₁.trans (Gap.exp _))
  · rw [rhs,Int.natAbs_natCast]
    exact le_trans (by unfold size;omega) (Gap.exp _)

theorem encoding : Encoding := by
  classical
  intro d P G x y i C n B k b U R hb hd hp hc he ha
  let S := Finset.univ.filter (fun l => BothSigns G l ∧ l ≠ i)
  have hs : ∀ l, l ∈ S ↔ BothSigns G l ∧ l ≠ i := by simp [S]
  let A := Local.code P x y n
  have hh : ∀ j, rhs P S k b U R j ≤ Linear.read (rows P S C U j) A.old :=
    (row_iff _ hs).mpr ha
  have hm : Fintype.card (Rows P S) ≤ 5*size B k b U := by
    have h₁ : S.card ≤ d := by simpa using S.card_le_univ
    have h₂ := hp.1
    simp only [Rows,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    unfold size
    omega
  have hm' : Fits (2^(size B k b U)) (rows P S C U) :=
    fits hc (Nat.pow_pos (by decide)) (le_trans (by unfold size;omega) (Gap.exp _))
      (le_trans (by unfold size;omega) (Gap.exp _))
  refine ⟨_,(Local.shape hb hd hp he R).impose hh hm hm' rhs_bound,?_⟩
  intro v hv hv'
  obtain ⟨h₁,h₂⟩ := Model.impose_sound hh hv
  exact ⟨_,Local.extract he h₁,(row_iff _ hs).mp h₂,
    fun j => hv' (.inl (.inr (.inr j)))⟩

end VASS.Ordinary.Raw.Logarithmic
