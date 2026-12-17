import Proofs.Upper.FLDual.Positions
import Proofs.Upper.FLOptions.Records

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Linear Linear.Ordered Linear.Ledger Retain Finset

def requestCuts {n : ℕ} (l r : ℕ) : Finset (Fin (n+1)) :=
  univ.filter fun t => l ≤ t.val ∧ t.val ≤ r

theorem OriginalWords.requests {d D n P N : ℕ} {S : Positions d n P}
    {R T : Finset (Fin d)} {K : Type} [Fintype K] (w : OriginalWords S D T K)
    {x : Stock d} (hp : Ledger.Paid T x (List.ofFn S.old)) (hR : R ⊆ T)
    (first last : Fin (N+1) → ℕ) (hint : ∀ i, last i < n)
    (b : ℝ) (B : ℕ)
    (hf : ∀ i f, Alternative S T x f →
      ¬ ∀ t, first i ≤ t → t ≤ last i → b ≤ reading R x f t) :
    ∃ z m a, Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m a
      (4*((N : ℝ)+1)*b) ∧
      (∀ k u, S.accepts (w.time k) u → u.length ≤ B*(w.word k).length →
        0 ≤ physicalPairing S T (physicalPrice T z m) a (w.time k) u) ∧
      ∀ i j, j ∈ testedRows T R → 4 ≤ ∑ t ∈ requestCuts (first i) (last i), m t j := by
  obtain ⟨U, inst, time, word, hnew, hcover⟩ := finite_options S w.time w.word B
  let cuts := fun i => requestCuts (n := n) (first i) (last i)
  have hi (i) (t : Fin (n+1)) (ht : t ∈ cuts i) : t.val < n :=
    (mem_filter.mp ht).2.2.trans_lt (hint i)
  have hfail (i) : ¬ ∃ f, Alternative S T x f ∧ ∀ t ∈ cuts i, b ≤ reading R x f t := by
    rintro ⟨f, ha, hl⟩
    apply hf i f ha
    intro t ht ht'
    exact hl ⟨t, by have := hint i; omega⟩ (mem_filter.mpr ⟨mem_univ _, ht, ht'⟩)
  obtain ⟨z, m, a, h, hn, hj⟩ := w.prices hp hR time word hnew cuts b hi hfail
  refine ⟨z, m, a, ?_, ?_, hj⟩
  · simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h
  · intro k u hu hl
    obtain ⟨j, ht, he⟩ := hcover k u hu hl
    rw [physicalPairing_eq, ← ht, ← he]
    exact hn j

end VASS.Ordinary.Raw.Terminal.Redemption.FL
