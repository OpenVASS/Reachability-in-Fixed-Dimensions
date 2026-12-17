import Statements.LowFace
import Proofs.Upper.SideFloor.Theorem

/-! Two distinct faces of codimension one cannot contain one another.
An omitted coordinate detecting the first face must be small on the second. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L u t n m : ℕ} {A B : ℝ} {b : Stock d}
variable {F : ℕ}

namespace LowFace

theorem eq_of_subset (hs : LowFace K T S x B) (hr : LowFace K T R y A)
    (h : R ⊆ S) : S = R := by
  apply Finset.Subset.antisymm _ h
  have he : rankOn K R = rankOn K S := Nat.succ.inj (hr.rank.trans hs.rank.symm)
  have hd := (rank_iff h).mp he
  obtain ⟨v,hv,hp⟩ := hr.positive
  intro i hi
  by_contra hi'
  have hz := hd v hv.1 0 K.zero_mem hv.2 i hi
  exact (hp i (Finset.mem_sdiff.mpr ⟨hs.subset hi,hi'⟩)).ne' hz

theorem witness (hs : LowFace K T S x B) (hr : LowFace K T R y A) (he : S ≠ R) :
    ∃ i ∈ T \ S, i ∈ R := by
  by_contra hn
  exact he (hs.eq_of_subset hr fun i hi => by
    by_contra hi'
    exact hn ⟨i,Finset.mem_sdiff.mpr ⟨hr.subset hi,hi'⟩,hi⟩)

theorem change (hs : LowFace K T S x B) (hr : LowFace K T R y B)
    (hl : ∀ i ∈ T \ S, 3*B ≤ x i) (hn : ∀ i ∈ T, 0 ≤ y i) (he : S ≠ R) :
    ∃ i ∈ T \ S, i ∈ R ∧ 2*B ≤ x i - y i := by
  obtain ⟨i,hi,hj⟩ := hs.witness hr he
  have hm := (le_mass hj (fun i h => hn i (hr.subset h))).trans hr.low
  exact ⟨i,hi,hj,by linarith only [hm,hl i hi]⟩

theorem travel_change (hs : LowFace K T S x B) (hr : LowFace K T R (x+p.sum) B)
    (hl : ∀ i ∈ T \ S, 3*B ≤ x i) (hp : Ledger.Paid T x p) (he : S ≠ R) :
    2*B ≤ travel T p := by
  obtain ⟨i,hi,_,hh⟩ := hs.change hr hl (fun _ h => hp.finish h) he
  rw [Pi.add_apply] at hh
  apply le_trans _ ((abs_sum p i).trans (le_travel (Finset.mem_sdiff.mp hi).1 p))
  linarith only [hh,neg_le_abs (p.sum i)]

end LowFace

theorem low_separation : LowSeparation := by
  obtain ⟨c,hc⟩ := mass_rank
  refine ⟨c,?_⟩
  intro d L H W T S x B K C hs hx hn hf h
  have hl (i) (hi : i ∈ T \ S) : 3*B ≤ x i := by
    obtain ⟨v,hv,hv'⟩ := h.positive
    have he := extra_rank h.subset h.rank hv hi (hv' _ hi).ne'
    have ht : insert i S ⊆ T := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 h.subset
    have hh : mass T x ≤ C * mass (insert i S) x :=
      (hc H W T _ x hs ht hx hn he).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (mass_nonneg (fun _ hi => hn _ (ht hi))))
    rw [show mass (insert i S) x = x i + mass S x from
      Finset.sum_insert (Finset.mem_sdiff.mp hi).2] at hh
    have hC : 0 < C := by unfold C;positivity
    have hw : 4*B ≤ x i + mass S x := by
      apply le_of_mul_le_mul_left _ hC
      linarith only [hf,hh]
    linarith only [hw,h.low]
  exact ⟨hl,fun _ _ hn hr => h.change hr hl hn,fun _ _ hp hr => h.travel_change hr hl hp⟩

end VASS.Ordinary.Raw.Terminal.Redemption
