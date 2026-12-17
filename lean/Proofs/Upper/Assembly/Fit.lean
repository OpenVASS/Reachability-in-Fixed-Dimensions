import Proofs.Upper.Assembly.Size

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}
variable {K : ℕ} {j' : Fin (h+1)} {n : (i : Fin h) → Fin (A.size i) → Fin (A.width i) → ℝ}
    {z : (i : Fin h) → Fin (A.size i+1) → Stock d} {E : Fin h → ℝ}

theorem gathered {α β : Type} [Fintype α] (f : α → β) (a : α → ℤ) (j : β)
    (ha : ∀ i, (a i).natAbs ≤ 2^K) (hc : Fintype.card α ≤ N) :
    (gather f a j).natAbs ≤ N*2^K := by
  have hh (i) : (if f i = j then a i else 0).natAbs ≤ 2^K := by
    split
    · exact ha i
    · exact Nat.zero_le _
  exact (sum_abs_le _ univ hh).trans (Nat.mul_le_mul_right _ hc)

theorem enough : 2*K*2^K ≤ coeff K := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem fits : 2^K ≤ coeff K := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem positive : 1 ≤ coeff K := (Nat.pow_pos (by decide : 0 < 2)).trans_le fits

theorem unit_abs {α : Type} (i j : α) : (unit i j).natAbs ≤ 1 := by unfold unit;split <;> decide

theorem Size.end_size (ha : A.Size K R) (i : Fin h) (b : Bool) :
    Fits (coeff K) (A.endRow i b) := by
  intro k a
  rw [endRow,Pi.add_apply]
  apply (Int.natAbs_add_le ..).trans
  have he := Nat.add_le_add (unit_abs (A.port i b k) a)
    (gathered (A.privateVar i b) _ a (ha.shifts i b k) (ha.sides i b).1)
  apply he.trans
  rw [coeff,Nat.succ_mul,two_mul,add_mul]
  have : 0 < 2^K := Nat.pow_pos (by decide)
  omega

theorem Size.check_size (ha : A.Size K R) (i : Fin h) :
    Fits (coeff K) (A.check i) := by
  rintro ⟨b,t⟩ j
  have hc : Fintype.card (Fin d ⊕ (A.side i b).Y) ≤ 2*K := by
    rw [Fintype.card_sum,Fintype.card_fin,two_mul]
    exact Nat.add_le_add ha.dim (ha.sides i b).1
  exact (gathered (A.varAt i b) _ j (ha.tests i b t) hc).trans enough

theorem Size.row_size (ha : A.Size K R) : Fits (coeff K) A.row := by
  rintro (⟨j,t⟩|⟨i,k⟩) a
  · exact (gathered (A.gapVar j) _ a (ha.localRows j t) (ha.gaps j).1).trans
      ((Nat.mul_le_mul_right _ (show K ≤ 2*K by omega)).trans enough)
  · rw [row,Pi.sub_apply]
    apply (Int.natAbs_sub_le ..).trans
    apply le_trans _ (enough (K := K))
    rw [two_mul,add_mul]
    have hc : Fintype.card (Fin d) ≤ K := by simpa using ha.dim
    exact Nat.add_le_add (gathered _ _ _ (ha.levels i k) hc) (gathered _ _ _ (ha.levels i k) hc)

theorem valid (ha : A.Size K R) (hl : A.Local) : A.system.Valid (coeff K) := by
  refine ⟨positive,ha.row_size,fun _ _ => (unit_abs _ _).trans positive,
    fun i => ?_,fun i => ?_,fun i j v hv => ?_⟩
  · refine ⟨positive,(fun j => nomatch j),ha.check_size i,ha.end_size i false,ha.end_size i true,
      (fun j => nomatch j),fun k a j => (ha.counts i k a j).trans fits,hl.support i,
      hl.mem i,(fun j => nomatch j)⟩
  · rintro (⟨j,t⟩|⟨j,k⟩) a
    · exact Nat.zero_le _
    · change ((if i = j then (A.slot j).level k else 0) a).natAbs ≤ _
      split
      · exact (ha.levels j k a).trans fits
      · exact Nat.zero_le _
  · change evaluate (A.level i j) v = 0
    rcases j with ⟨j,t⟩ | ⟨j,k⟩
    · exact zero_row _
    · rw [level]
      split
      · subst j
        exact ((hl.space i).1 _).mp hv k
      · exact zero_row _

end Assembly
end
end VASS.Ordinary.Raw.Terminal
