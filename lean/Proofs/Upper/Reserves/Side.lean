import Proofs.Upper.Reserves.Loss

namespace VASS.Linear.Ordered.Schedule

variable {d n : ℕ} {D : Finset (Fin d)} {H : Submodule ℝ (Stock d)}
    {x : Stock d} {A : Schedule d n} {r : Fin n → ℝ} {C : ℝ}

theorem Guarded.credit_covers (h : A.Guarded D H x)
    (hc : ∀ k i, -(A.direction k i : ℝ) ≤ C) (hr : ∀ k, 0 < r k) (i : Fin d) (hi : i ∈ D) :
    A.initial x r i ≤ x i + ∑ k, A.credit C r i k := by
  have hn := h.credit_nonneg hc hr i hi
  unfold initial
  cases he : A.activation i using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hn k)
  | succ k =>
    simp only [Fin.cases_succ]
    apply le_add_of_nonneg_of_le (h.nonneg i)
    apply le_trans _ (Finset.single_le_sum (f := A.credit C r i) (fun j _ => hn j)
      (Finset.mem_univ k))
    simp only [credit,he,lt_self_iff_false,if_false,mul_zero,add_zero]
    exact le_mul_of_one_le_right (hr k).le (by exact_mod_cast h.hit i hi k he.symm)

theorem Guarded.member (h : A.Guarded D H x) (r : Fin n → ℝ) : A.movement r ∈ H :=
  H.sum_mem fun k _ => H.smul_mem _ (h.mem k)

theorem initialize_side : InitializeSide := by
  intro d n A D H x hs h
  obtain ⟨C,hc,hd,hv⟩ := loss_bound A
  obtain ⟨r,hr,he⟩ := h.reserve hc
  have hm := h.member r
  have hp (i : Fin d) (hi : i ∈ D) : 0 < A.endpoint x r i := by
    have hb := h.credit_covers hv hr i hi
    rw [credit_sum] at hb
    rw [endpoint,Pi.add_apply]
    linarith [he i hi]
  refine ⟨r,⟨hr,?_,⟨?_,hp⟩⟩,hm⟩
  · intro i hi
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hd (tail_nonneg hr _)).trans_lt (he i hi))
  · intro i
    by_cases hi : i ∈ D
    · exact (hp i hi).le
    · rw [endpoint,Pi.add_apply,hs _ hm i hi,add_zero];exact h.nonneg i

end VASS.Linear.Ordered.Schedule
