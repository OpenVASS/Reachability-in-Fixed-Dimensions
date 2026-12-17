import Statements.LetterCut
import Proofs.Upper.OmitTests.Mass

/-! Lower the old entrance and exit by a common vector. The only
extra hypothesis needed for each capped site is an upper bound on
its gain from every cut to the end of the visit. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}


namespace ExitCap

noncomputable def cap (R : Finset (Fin d)) (y : Stock d) (B : ℝ) : Stock d :=
  fun i => if i ∈ R then y i else min (y i) B

theorem lower (R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (B : ℝ) :
    cap R (x+p.sum) B - p.sum ≤ x := by
  intro i
  rw [Pi.sub_apply,sub_le_iff_le_add,cap,Pi.add_apply]
  split
  · exact le_rfl
  exact min_le_left _ _

theorem paid (hp : Ledger.Paid T x p)
    (hs : ∀ u v, p = u++v → ∀ i ∈ T \ R, v.sum i ≤ B) :
    Ledger.Paid T (cap R (x+p.sum) B - p.sum) p := by
  rintro u ⟨v,he⟩ i hi
  have ht : v.sum i ≤ (x+p.sum) i := by
    have hh := hp u ⟨v,he⟩ i hi
    rw [← he,List.sum_append,Pi.add_apply,Pi.add_apply]
    linarith only [hh]
  have hc : v.sum i ≤ cap R (x+p.sum) B i := by
    rw [cap]
    split
    · exact ht
    exact le_min ht (hs u v he.symm i (Finset.mem_sdiff.mpr ⟨hi,by assumption⟩))
  rw [Pi.sub_apply]
  have hs' : p.sum i = u.sum i + v.sum i := by
    rw [← he,List.sum_append,Pi.add_apply]
  linarith only [hs',hc]

theorem charge {U : ℝ} (hr : R ⊆ T) (hu : mass R y ≤ U) (hb : 0 ≤ B) :
    mass T (cap R y B) ≤ U + d*B := by
  have he : mass T (cap R y B) = mass R y + mass (T \ R) (cap R y B) := by
    unfold mass
    rw [← Finset.sum_sdiff hr,add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by simp [cap,hi])
  have hd : (T \ R).card ≤ d :=
    (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  rw [he]
  apply add_le_add hu
  calc
    _ ≤ ∑ _i ∈ T \ R, B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [cap,if_neg (Finset.mem_sdiff.mp hi).2]
      exact min_le_right _ _
    _ = (T \ R).card * B := by simp
    _ ≤ (d:ℝ)*B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hb

theorem retain (hc : C.Valid G A) (h : PhysicalRetention G A P T K)
    (hp : Ledger.Paid T x C.moves)
    (hs : ∀ u v, C.moves = u++v → ∀ i ∈ T \ R, v.sum i ≤ B) :
    ∃ q, OfferedList G A C.first C.last q ∧ Budget C.letter C.moves q ∧
      Ledger.Paid T x q ∧ (∀ i ∈ T, C.moves.sum i - q.sum i ≤ 0) ∧
      16 * travel Finset.univ q ≤ K * mass T (cap R (x+C.moves.sum) B) := by
  let y := cap R (x+C.moves.sum) B
  have hp' := paid hp hs
  have hy (i) (hi : i ∈ T) : 0 ≤ y i := by
    simpa only [sub_add_cancel] using hp'.finish hi
  obtain ⟨q,hq,hb,hm,ht⟩ := h C hc (y-C.moves.sum) y hp' hy (by
    rw [sub_add_cancel]
    exact fun _ _ => le_rfl)
  refine ⟨q,hq,hb,hm.paid.mono (fun i _ => lower R x C.moves B i),?_,ht⟩
  intro i hi
  have he := hm.exit i hi
  rw [Pi.add_apply,Pi.sub_apply] at he
  linarith only [he]

end ExitCap
end VASS.Ordinary.Raw.Terminal.Retain
