import Proofs.Upper.LetterCut.Price
import Proofs.Upper.LetterCut.Cap

/-! Only the maximum retained mass inside the visit is charged.
All original tests receive their old exits or more, even when some
of the omitted stocks were arbitrarily large. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}


theorem letter_cut : LetterCut := by
  obtain ⟨c,hc⟩ := letter_price
  refine ⟨c,?_⟩
  intro d P K G A T R C x B E hr hv hphys hn hp hb
  have h₀ := hb _ (List.prefix_refl _)
  have hB := (mass_nonneg (T := R) (x := x+C.moves.sum)
    (fun _ hi => hp.finish (hr hi))).trans h₀
  have hcap : ∀ u v, C.moves = u++v → ∀ i ∈ T \ R, v.sum i ≤ E*(2*B) := by
    intro u v he i hi
    have hs : v ⊆ C.moves := by
      rw [he]
      exact fun _ hh => List.mem_append_right _ hh
    apply (hc _ T R hn _ (NoGain.subsum hv hs) _ hi).trans
    exact mul_le_mul_of_nonneg_left (NoGain.suffix_mass hr hp hb he) (Nat.cast_nonneg _)
  obtain ⟨q,hq,hb',hp',he,ht⟩ := ExitCap.retain hv hphys hp hcap
  refine ⟨q,hq,hb',hp',he,ht.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (ExitCap.charge hr h₀ (by positivity : 0 ≤ E*(2*B))).trans
  exact le_of_eq (by ring)

end VASS.Ordinary.Raw.Terminal.Retain
