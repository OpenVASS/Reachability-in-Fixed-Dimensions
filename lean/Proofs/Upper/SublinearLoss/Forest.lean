import Proofs.Upper.SublinearLoss.Finish

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

def Claim (d : ℕ) (I J K O : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    [DecidableEq O] (m : ℝ) (n : ℕ) :=
  ∀ {X : Track d I J K O} {A : Data} {G : Layout O} {s : Span} {U P : Finset O} {R T : ℝ},
    Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A →
    Runs X G s U A m → G.Nested s U → G.calm s U X.rate T →
    P ⊆ G.roots s U → P.Nonempty → index X G s U P A.width < n →
    m ≤ R → R^(exponent n) ≤ T → -X.cost s ≤ T/R * X.bill G s U A.precision

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Claim.forest (ih : Claim d I J K O m n) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hc : G.calm s U X.rate T)
    (hi : ∀ r : Span, r.inside s → r.good → ∀ P, index X G r U P A.width < n)
    (hr : m ≤ R) (ht : R^(exponent n) ≤ T) :
    -X.cost s ≤ T/R * X.bill G s U A.precision := by
  rcases eq_empty_or_nonempty U with he|hu
  · subst U
    have hf : G.fixed s ∅ (fun t => (X t).price) := by simp [Layout.fixed]
    exact (hrd.fixed hx hn hf hrd.pos.le).trans
      (mul_le_mul_of_nonneg_right (initial hrd.large hr ht) (hx.bill_nonneg _))
  have h (r) (he : r ∈ s.parts (G.split U)) :
      -X.cost r ≤ T/R * X.bill G r U A.precision := by
    obtain ⟨hg,hs,_⟩ := mem_parts.mp he
    exact ih hrd (hx.sub hs hg) (hn.sub hs Subset.rfl) (hc.sub hs Subset.rfl)
      Subset.rfl (hn.piece_roots r he hu) (hi r hs hg _) hr ht
  have e := sum_le_sum h
  rw [sum_neg_distrib,X.sum_cost (parts_divide ..),← mul_sum,X.sum_bill] at e
  exact e

theorem Claim.less (ih : Claim d I J K O m n) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hc : G.calm s U X.rate T)
    (hu : U.card < V.card) (hi : index Y H r V W A.width < n+1)
    (hr : m ≤ R) (ht : R^(exponent n) ≤ T) :
    -X.cost s ≤ T/R * X.bill G s U A.precision :=
  ih.forest hrd hx hn hc (fun _ hs hg _ =>
    lt_of_lt_of_le (smaller (hx.sub hs hg) hu) (Nat.le_of_lt_succ hi)) hr ht

omit [Fintype J] [Fintype K] in
theorem uncut_more (hx : Runs X G s U A m) (hp : P ⊆ G.roots s U)
    (he : G.roots s (U \ P) ≠ ∅) :
    index X G s U (G.roots s U) A.width < index Y H r U P A.width := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hi,hw⟩ := Layout.mem_roots.mp hi
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
  apply promote hx
  apply card_lt_card
  exact ⟨sdiff_subset_sdiff Subset.rfl hp,
    fun h => (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hu,hn⟩))).2 (Layout.mem_roots.mpr ⟨hu,hw⟩)⟩

end Loss

end VASS.Ordinary.Travel.Pricing
