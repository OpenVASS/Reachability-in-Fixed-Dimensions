import Statements.LowFace
import Proofs.Upper.GapReserve.Pieces

/-! Lower the test threshold once more after choosing the uniform width.
The original omitted coordinate controls the travel of the whole piece. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L u t n m : ℕ} {A B : ℝ} {b : Stock d}
variable {F : ℕ}

namespace Reserve

theorem low_budget : ∃ c, ∀ d L, (d+1)*(factor d L + 1) ≤ elementary c (d+L) := by
  obtain ⟨b,hb⟩ := budget
  let f (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start f
  have hd : Bounds.Within (elementaryFamily f) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hf : Bounds.Within (elementaryFamily f) (fun p => factor p.1 p.2) :=
    ⟨b,fun p => hb p.1 p.2⟩
  obtain ⟨c,hc⟩ := (hd.add (.const 1)).mul (hf.add (.const 1))
  exact ⟨c,fun d L => hc (d,L)⟩

theorem low_limit (hu : 1 ≤ u) (hF : 1 ≤ F)
    (ht : (d+1)*(m+1)*u*F ≤ t) (hb : t * travel T p ≤ F*B) :
    m*u ≤ t ∧ (d * ((m*u : ℕ) : ℝ) + 1) * travel T p ≤ B := by
  have he : (d+1)*(m+1)*u = d*(m*u) + (d+m+1)*u := by ring
  have h₁ : d*(m*u)+1 ≤ (d+1)*(m+1)*u := by
    rw [he]
    exact Nat.add_le_add_left (Nat.mul_pos (Nat.succ_pos _) hu) _
  have h₂ : m*u ≤ (d+1)*(m+1)*u := Nat.mul_le_mul_right _
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  refine ⟨h₂.trans ((Nat.le_mul_of_pos_right _ hF).trans ht),?_⟩
  have hv : (d*(m*u)+1)*F ≤ t := (Nat.mul_le_mul_right _ h₁).trans ht
  have hl : (d * ((m*u : ℕ) : ℝ) + 1) * F ≤ t := by exact_mod_cast hv
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hF)
  rw [← mul_assoc,mul_comm (F : ℝ)]
  exact (mul_le_mul_of_nonneg_right hl (travel_nonneg T p)).trans hb

theorem low_cuts (hS : S ⊆ T) (h : ∀ i ∈ S, x i < m * travel T p)
    (hb : (d * (m : ℝ) + 1) * travel T p ≤ B) :
    ∀ v, v <+: p → mass S (x+v.sum) ≤ B := by
  have hm : mass S x ≤ d * ((m : ℝ) * travel T p) := by
    have hd : S.card ≤ d := S.card_le_univ.trans (Fintype.card_fin _).le
    calc
      mass S x ≤ ∑ _ ∈ S, m * travel T p := Finset.sum_le_sum (fun i hi => (h i hi).le)
      _ = S.card * (m * travel T p) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
        (mul_nonneg (Nat.cast_nonneg _) (travel_nonneg _ _))
  intro v hv
  obtain ⟨w,rfl⟩ := hv
  apply (mass_exit hS x v).trans
  rw [travel_append] at hm hb
  linarith only [hm,hb,travel_nonneg T w]

end Reserve

theorem low_piece : LowPiece := by
  classical
  obtain ⟨c,hc⟩ := Reserve.low_budget
  refine ⟨c,?_⟩
  intro d L u t F H W T R x p B K hs hr hx hp hu hF ht hb ho
  have hn : (T \ R).Nonempty := by
    by_contra h
    exact hr.2 fun i hi => by
      by_contra hi'
      exact h ⟨i,Finset.mem_sdiff.mpr ⟨hi,hi'⟩⟩
  obtain ⟨i,hi⟩ := hn
  have hv := (ho i hi).trans ((le_mass (Finset.mem_sdiff.mp hi).1
    (fun _ hj => hp.start hj)).trans hb)
  obtain ⟨ht',hv'⟩ := Reserve.low_limit hu hF
    ((Nat.mul_le_mul_right F (Nat.mul_le_mul_right u (hc d L))).trans ht) hv
  let m := Reserve.factor d L * u
  let Q := R.filter (fun i => x i < m * travel T p)
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have ho' (i) (hi : i ∈ T \ Q) : m * travel T p ≤ x i := by
    obtain ⟨hi,hq⟩ := Finset.mem_sdiff.mp hi
    by_cases hj : i ∈ R
    · exact le_of_not_gt fun hlt => hq (Finset.mem_filter.mpr ⟨hj,hlt⟩)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht') (travel_nonneg T p)).trans
      (ho i (Finset.mem_sdiff.mpr ⟨hi,hj⟩))
  obtain ⟨S,hS,b,hh,hh'⟩ := Reserve.choose hs (hQ.trans hr.1) hx hp hu ho'
  have high (j) (hj : j ∈ S) : x j < m * travel T p := (Finset.mem_filter.mp (hS hj)).2
  have low := Reserve.low_cuts ((hS.trans hQ).trans hr.1) high hv'
  have hv'' : travel T p ≤ B := (le_mul_of_one_le_left (travel_nonneg T p)
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans hv'
  refine ⟨hv'',S,hS.trans hQ,b,hh,hh',?_,low⟩
  rintro ⟨j,hj⟩ l hl
  have h₀ := hp.start (hr.1 (hQ (hS hj)))
  have he : 0 < travel T p :=
    pos_of_mul_pos_right (h₀.trans_lt (high j hj)) (Nat.cast_nonneg _)
  exact (mul_pos (Nat.cast_pos.mpr hu) he).trans_le (hh.large_left hl).1

end VASS.Ordinary.Raw.Terminal.Redemption
