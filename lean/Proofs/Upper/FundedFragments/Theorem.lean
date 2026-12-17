import Proofs.Upper.FundedFragments.Append

/-! Apply a lower rule to each financed fragment. A rank drop
of two pays for an ordinary call. A single rank drop pays for
the reserved call with the smaller set of tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {funds : List (Sponsor d P)} {debt : Sponsor d P}

theorem Financed.plan
    (hc : Financed (silentSpace H A.waiting) T x funds δ L y F)
    (ih : Joint e c j) (sc : Scene G A H L) (hV : SmallKernel (silentSpace H A.waiting) L)
    (hu : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*j+2)
    (hz : Z.Funded T) (hy : y-x ∈ silentSpace H A.waiting) (hP : P ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : 1 ≤ (L+1 : ℝ)*δ) (hf : F.Valid G A)
    (hp : Ledger.Paid T y F.moves) (hX : selectionCost e 3 1 L ≤ X) :
    PendingPlan G A Z (silentSpace H A.waiting) T funds δ (σ • y)
      F.first F.last (scaled σ F.moves) c j X X h := by
  obtain ⟨R,hr,hfree,hh⟩ := hc
  have ho := scaled_offers hf.source hσ.le
  have hp' := (hp.sub hr).scale hσ.le
  have hfree' := scaled_free hfree hσ.le
  rcases hh with hh|⟨hh,B,hB,r,ρ,hq,hg,hρ,hρ',hl,hlim⟩
  · have h₁ : Base j (rankOn H A.waiting) (silentSpace H A.waiting) R := by
      unfold Base
      omega
    have h₂ := ih.1 (h := h) G A H R _ _ sc h₁ hf.end_le ho hp' hX
    exact PendingPlan.ordinary (h₂.restore hfree') hz funds hδ.le
  have h₁ := hg.ready hf hr hy hq hP hσ hσ' hδ hδ' hρ hρ' hd hl
  have h₂ := ih.2 (h := h) G A H _ R _ _ sc hV (by omega) hf.end_le ho hp' h₁ hX
  apply PendingPlan.client h₂ hz hB hδ.le _ hfree'
  intro i hi
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hg.nonneg hσ') hρ.le).trans
    (hlim _ hi)

theorem funded_fragments : FundedFragments := by
  intro d P L a b c e j X h G A H Z T x y funds fs δ σ V
    ih sc hV hu hz hy hP hσ hσ' hδ hδ' hd hf hp hX
  induction hf with
  | nil ha =>
    exact PendingPlan.empty hz ha (fun _ hi => (hp.scale hσ.le).start hi)
      funds (by positivity)
  | @cons y a b F fs ha hF hc _ more =>
    rw [moves_cons] at hp ⊢
    have hh := hc.plan (h := h) ih sc hV hu (hz.part (le_refl 0)) hy hP
      hσ hσ' hδ hδ' hd hF hp.first hX
    have ht := more (advance sc hF.source hy) hp.last
    have hu' : PendingPlan G A (Z.part 1) V T funds (fs.length*δ) (σ • (y+F.moves.sum))
        F.last b (scaled σ (moves fs)) c j (fs.length*X) X h := by simpa using ht
    have h₁ := (hh.sub ha le_rfl).join_scaled hu' le_rfl hδ.le
      (mul_nonneg (Nat.cast_nonneg _) hδ.le) le_rfl zero_le_one
    rw [List.length_cons,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_comm _ δ,
        Nat.add_comm _ X]
    simpa only [zero_add,Reservation.part_one] using h₁

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
