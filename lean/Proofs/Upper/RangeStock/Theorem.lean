import Proofs.Upper.RangeStock.Sections

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {M : Stock d} {f : ℝ → ℕ} {g : Stock d → ℝ}

namespace Mark

/-- Restart with the maxima of the remaining suffix. This can only
increase the two counts. The new score pays for the exception. -/
theorem divide (hl : 1 ≤ L) (hp : Ledger.Paid T x (moves cs))
    (hm : Maximum M x cs) :
    ∃ n, score T M L (mass T x) + n ≤ 2*T.card ∧ Ranges T L x cs n := by
  induction m : cs.length using Nat.strong_induction_on generalizing cs x M with
  | h m ih =>
    rcases section_end cs (le_refl (score T M L (mass T x))) with h|⟨us,C,ds,rfl,hs,hg⟩
    · refine ⟨0,total ..,.last (classify hl hp ?_ h)⟩
      rwa [List.append_nil]
    rw [moves_append,moves_cons] at hp
    have hr := classify hl hp.first hm hs
    obtain ⟨y,hy⟩ := maximum_exists (x+(moves us).sum+C.moves.sum) ds
    have hy' : y ≤ M := by
      have h : Maximum M x ((us++[C])++ds) := by
        simpa only [List.append_assoc,List.singleton_append] using hm
      apply h.suffix
      simpa [add_assoc] using hy
    obtain ⟨n,hn,ht⟩ := ih ds.length (by simp at m; omega) hp.last.last hy rfl
    have he := hg.trans_le (decrease hy' ..)
    exact ⟨n+1,by omega,.cons hr ht⟩

end Mark

theorem range_stock : RangeStock := by
  intro d P T L x cs hl hp
  obtain ⟨M,hm⟩ := maximum_exists x cs
  obtain ⟨n,hn,h⟩ := Mark.divide hl hp hm
  exact ⟨n,(Nat.le_add_left ..).trans hn,h⟩

end Retain
end VASS.Ordinary.Raw.Terminal
