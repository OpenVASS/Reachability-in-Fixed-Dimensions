import Proofs.Upper.SampleBlocks.Cover

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

def blockWeight (n : ℕ) (α : ℝ) (t : ℕ) := if t < n then α else 0

theorem block_charge (hp : Ledger.Paid T x p) (ha : 0 ≤ α) :
    chargeAt T x p (blockWeight p.length α) ≤ α * (mass T x + mass T (x+p.sum)) := by
  unfold chargeAt toll
  cases h : p.length with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,blockWeight,lt_self_iff_false,
      if_false,zero_mul,add_zero]
    exact mul_nonneg ha (add_nonneg (mass_nonneg fun _ hi => hp.start hi)
      (mass_nonneg fun _ hi => hp.finish hi))
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · have he : levelAt T x p (n+1) = mass T (x+p.sum) := h ▸ level_end T x p
      simp [blockWeight,abs_of_nonneg ha,he,mul_add]
    · intro t ht
      have := Finset.mem_range.mp ht
      simp [blockWeight,show t < n+1 by omega,show t+1 < n+1 by omega]

theorem Covers.block (hp : Ledger.Paid T x p) (ha : 0 ≤ α) (hb : α ≤ 1)
    (hc : ∀ u, u <+: p → α * mass T (x + u.sum) ≤ M) :
    Covers T x p (scaled α p) (blockWeight p.length α) M (α * (mass T x + mass T (x+p.sum))) := by
  refine ⟨by simp [scaled],?_,by simp [blockWeight],?_,block_charge hp ha⟩
  · intro t _ ht
    simp [scaled,blockWeight,ht]
  · intro t ht
    rw [blockWeight,if_pos ht]
    exact ⟨⟨ha,hb⟩,hc _ (List.take_prefix ..),hc _ (List.take_prefix ..)⟩

theorem Covers.ignore (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (hm : 0 ≤ M) :
    Covers T x p (scaled 0 p) (blockWeight p.length 0) M 0 := by
  refine ⟨by simp [scaled],?_,by simp [blockWeight],?_,?_⟩
  · intro t _ _
    simp [scaled,blockWeight]
  · intro t _
    simp [blockWeight,hm]
  · simp [chargeAt,toll,blockWeight]

theorem cover_blocks (hw : Intervals T M x p q F) (hp : Ledger.Paid T x p) :
    ∃ a, Covers T x p q a M F := by
  induction hw with
  | block ha hb hc => exact ⟨_,.block hp ha hb hc⟩
  | append _ _ ih ih' =>
    obtain ⟨a,h⟩ := ih hp.first
    obtain ⟨b,g⟩ := ih' hp.last
    exact ⟨_,h.append g hp.first⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
