import Statements.SegmentPrice
import Proofs.Upper.SampleBlocks.Theorem

/-! Sample exactly the middle block. On an omitted test
the stock stays strictly above the possible jump size. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

def segmentWeight (l r j : ℕ) :=
  joinAt (l+r) (joinAt l (blockWeight l 0) (blockWeight r 1)) (blockWeight j 0)

theorem active_segment {j l r : ℕ} (ha : 0 < segmentWeight l r j k) : l ≤ k ∧ k < l+r := by
  by_cases h : k < l+r
  · rw [segmentWeight,join_left _ _ h] at ha
    refine ⟨le_of_not_gt (fun hk => ?_),h⟩
    rw [join_left _ _ hk] at ha
    simp [blockWeight] at ha
  · simp [segmentWeight,joinAt,h,blockWeight] at ha

theorem PricesAt.stable (hr : PricesAt T x f ρ s) (he : List.ofFn f = u++v++w)
    (hi : i ∈ T) (h : ∀ p, p <+: v → s < (x+u.sum+p.sum) i)
    (hk : k < v.length) (ht : u.length+k < n) : ρ (u.length+k) i = ρ u.length i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    rw [← hprev,Nat.add_succ]
    symm
    by_contra hj
    have hb := hr.2.2 (u.length+k) ht i hi hj
    rw [he,List.take_append_of_le_length (by rw [List.length_append]; omega),
      Nat.add_assoc,List.take_length_add_append,List.sum_append,← add_assoc] at hb
    exact (h _ (List.take_prefix ..)).not_ge hb

theorem PricesAt.segment (hr : PricesAt T x f ρ s) (he : List.ofFn f = u++v++w)
    (h : ∀ i ∈ T \ U, ∀ p, p <+: v → s < (x+u.sum+p.sum) i) :
    FixedOff U n ρ (segmentWeight u.length v.length w.length) (ρ u.length) := by
  intro t ht ha i hi
  by_cases hit : i ∈ T
  · obtain ⟨hl,hr'⟩ := active_segment ha
    obtain ⟨k,rfl⟩ := Nat.le.dest hl
    exact hr.stable he hit (h _ (Finset.mem_sdiff.mpr ⟨hit,hi⟩)) (by omega) ht
  · exact (hr.fixed hit t).trans (hr.fixed hit u.length).symm

theorem segment_cover (hp : Ledger.Paid U x (u++v++w)) (hm : 0 ≤ M)
    (h : Roof U (x+u.sum) v M) :
    Covers U x (u++v++w) (scaled 0 u ++ scaled 1 v ++ scaled 0 w)
      (segmentWeight u.length v.length w.length) M
      (mass U (x+u.sum)+mass U (x+u.sum+v.sum)) := by
  have h₁ := Covers.ignore U x u hm
  have h₂ := Covers.block hp.first.last zero_le_one le_rfl
    (M := M) (fun p hp => by rw [one_mul]; exact h p hp)
  have h₃ := Covers.ignore U (x+(u++v).sum) w hm
  simpa only [one_mul,zero_add,add_zero,List.length_append,segmentWeight] using
    (h₁.append h₂ hp.first.first).append h₃ hp.first

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
