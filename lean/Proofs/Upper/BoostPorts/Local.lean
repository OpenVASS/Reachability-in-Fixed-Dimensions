import Proofs.Upper.BoostPorts.Ties

namespace VASS.Ordinary.Raw.Boost

open Chain Linear Journey
variable {d M R P Q D n : ℕ}
    {x y : Config d} {i j l : Fin d} {s : Stocking d}
    {J : Journey d} {f g : Row d} {b : ℤ} {A : Model d}

open scoped Classical

theorem fits (hh : Fits M A.row) (hm : 0 < M) : Fits M (row A i) := by
  have h (j : Fin d) (u : Unit) : (extra i j u).natAbs ≤ M := by
    unfold extra
    split
    · exact one_fits _ _ hm
    · exact Nat.zero_le _
  rintro (k|j|j) (a|l|l|u) <;>
    simp only [row,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg,Pi.zero_apply] <;>
    first | exact hh _ _ | exact h _ _ | exact one_fits _ _ hm | exact Nat.zero_le _

theorem local_wrap (h : A.Local (boost J.start i n).stock (boost J.finish i n).stock P R) :
    (wrap A J i n).Local J.start.stock J.finish.stock (P+(d+1)) R := by
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩
  · change Fintype.card (Vars A) ≤ _
    simp only [Vars,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    have := h.cols
    omega
  · change Fintype.card (Rows A) + d ≤ _
    simp only [Rows,Fintype.card_sum,Fintype.card_fin]
    have := h.rows
    omega
  · exact fits (fun _ _ => (h.coeff _ _).trans (Gap.exp_mono (by omega))) (Nat.pow_pos (by decide))
  · change SmallReadings _ (row A i) (wrap A J i n).old
    rintro (k|j|j)
    · rw [usual]
      exact (h.rhs k).trans (Gap.exp_mono (by omega))
    · rw [first_old (J := J) h.start]
      exact Nat.zero_le _
    · rw [last_old (J := J) h.finish]
      exact Nat.zero_le _

theorem test_fits (hf : ∀ j, (f j).natAbs ≤ M) (hg : ∀ j, (g j).natAbs ≤ M) :
    Fits (2^(M+1)) (test A f g) := by
  have h := (Nat.le_succ M).trans (Gap.exp _)
  rintro _ (k|j|j|u)
  · exact Nat.zero_le _
  · exact (hf _).trans h
  · exact (hg _).trans h
  · exact Nat.zero_le _

theorem old (A : Model d) (i : Fin d) (n : ℕ)
    (he : b ≤ Linear.read f J.start.stock + Linear.read g J.finish.stock) :
    ∀ u : Unit, (fun _ => b) u ≤ Linear.read (test A f g u) (wrap A J i n).old := by
  intro u
  rw [read_test]
  exact he

end VASS.Ordinary.Raw.Boost
