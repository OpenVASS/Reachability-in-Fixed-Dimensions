import Proofs.Upper.FLOffsets.Removal
import Proofs.Upper.FLOffsets.Blocks

/-! FL §4. Removing the large stretches and then the medium
stretches contributes two powers of the branching factor.
Every remaining block allows one more row to be removed. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

variable {d A K : ℕ} {W : Stretches d} {offset : Fin d → ℝ}

theorem bounded_string (g : Geometry W A offset) (est : StringEstimate W K) (hA : 2 ≤ A)
    {D : Finset (Fin d)} {a b r : ℕ} (h : Available W D a b)
    (hcard : (D \ W.basis).card ≤ r) :
    b-a+1 ≤ stretchBound d A K r := by
  let Q := branchBound d A K
  let F := Q+1
  have hF : 0 < F := Nat.succ_pos Q
  have hp (n : ℕ) : 0 < F^n := pow_pos hF n
  induction r using Nat.strong_induction_on generalizing D a b with
  | h r ih =>
    have hlarge := large_count g h est hA
    have no_large (p q : ℕ) (hpa : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
        (hdis : Disjoint (largeIndices W D offset A K a b) (Finset.Ico p q)) :
        q-p+1 ≤ F^(2*r+1) := by
      rcases lt_or_eq_of_le hpq with hpq|rfl
      · have h' := h.subrange g hpa hqb hpq
        have hn : ∀ i ∈ Finset.Ico p q, W.heights i ≤ normalization W D offset A K := by
          intro i hi
          apply le_of_not_gt
          intro hl
          have he := Finset.mem_Ico.mp hi
          apply Finset.disjoint_left.mp hdis _ hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨hpa.trans he.1,he.2.trans_le hqb⟩,hl⟩
        rcases le_or_gt (offsetCap W D offset) (2*W.scale) with hsmall|hbig
        · have he := small_offset_count g h' est hA hn hsmall
          calc
            q-p+1 ≤ F := Nat.succ_le_succ he
            _ ≤ F^(2*r+1) := by simpa using Nat.pow_le_pow_right hF (show 1 ≤ 2*r+1 by omega)
        have hmedium := medium_count g h' est hA hn hbig
        have hgap (l t : ℕ) (hl : p ≤ l) (hlt : l ≤ t) (ht : t ≤ q)
            (hd : Disjoint (mediumIndices W D offset A p q) (Finset.Ico l t)) :
            t-l ≤ F^(2*r)-1 := by
          rcases lt_or_eq_of_le hlt with hlt|rfl
          · have hm : ∀ i ∈ Finset.Ico l t, (2:ℝ)*A*W.heights i < offsetCap W D offset := by
              intro i hi
              apply lt_of_not_ge
              intro he
              have hm := Finset.mem_Ico.mp hi
              exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨hl.trans hm.1,hm.2.trans_le ht⟩,he⟩) hi
            obtain ⟨j,_,hnext,hless⟩ := remove_row g (h'.subrange g hl ht hlt) hbig hm
            have hj := hless.trans_le hcard
            have he := ih ((D.erase j \ W.basis).card) hj hnext le_rfl
            have hm' : stretchBound d A K ((D.erase j \ W.basis).card) ≤ F^(2*r) := by
              apply Nat.pow_le_pow_right hF
              omega
            have hb := he.trans hm'
            omega
          simp
        have he := count_blocks hpq.le (Finset.filter_subset _ _) hgap
        calc
          _ ≤ ((mediumIndices W D offset A p q).card+1)*(F^(2*r)-1+1) := he
          _ ≤ F*F^(2*r) := Nat.mul_le_mul (Nat.succ_le_succ hmedium) (by have := hp (2*r); omega)
          _ = _ := by rw [pow_succ,Nat.mul_comm]
      · simpa using Nat.succ_le_of_lt (hp (2*r+1))
    have he := count_blocks (F:=F^(2*r+1)-1) h.ordered.le (Finset.filter_subset _ _)
      (fun p q hpq hpq' hq hd => by have := no_large p q hpq hpq' hq hd; omega)
    calc
      b-a+1 ≤ ((largeIndices W D offset A K a b).card+1)*(F^(2*r+1)-1+1) := he
      _ ≤ F*F^(2*r+1) := Nat.mul_le_mul (Nat.succ_le_succ hlarge)
        (by have := hp (2*r+1); omega)
      _ = stretchBound d A K r := by
        change F*F^(2*r+1) = F^(2*(r+1))
        rw [show 2*(r+1) = (2*r+1)+1 by omega]
        exact (Nat.mul_comm _ _).trans (pow_succ _ _).symm

theorem offsets_bound (g : Geometry W A offset) (est : StringEstimate W K) (hA : 2 ≤ A) :
    W.count+1 ≤ stretchBound d A K (W.tests \ W.basis).card := by
  by_cases h : 0 < W.count
  · have hav : Available W W.tests 0 W.count :=
      ⟨g.subset,fun _ hj => hj,h,le_rfl,
        fun j hj _ _ _ => False.elim ((Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hj).1)⟩
    simpa only [Nat.sub_zero] using bounded_string g est hA hav le_rfl
  have he : W.count = 0 := by omega
  rw [he,Nat.zero_add]
  exact Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)

theorem offsets_bound_dim (g : Geometry W A offset) (est : StringEstimate W K) (hA : 2 ≤ A) :
    W.count+1 ≤ stretchBound d A K d := by
  refine (offsets_bound g est hA).trans ?_
  have hc : (W.tests \ W.basis).card ≤ d := by
    simpa using Finset.card_le_univ (W.tests \ W.basis)
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
