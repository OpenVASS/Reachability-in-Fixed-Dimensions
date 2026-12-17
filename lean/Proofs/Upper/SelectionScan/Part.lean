import Statements.SelectionScan
import Proofs.Upper.SelectionPart.Theorem
import Proofs.Upper.PlanarScan.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d c k l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

theorem RankAllowance.selectable (hh : RankAllowance (dimension H) L d r k)
    (J : Finset (Fin d)) (A : Chunk d) : Selectable H J L r k A := by
  have := rank_sum H A.waiting
  by_cases h : dimension (silentSpace H A.waiting) ≤ 2
  · exact .inl (.inr h)
  unfold RankAllowance at hh
  exact .inr (by omega)

namespace Scales

def budget (c r k L : ℕ) (R : ℕ → ℕ) (x : ℕ) := selectionCost c r k (L+R x)

theorem budget_mono (c r k L : ℕ) (h : Monotone R) : Monotone (budget c r k L R) :=
  fun _ _ he => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left (h he) _)

theorem pick :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (L U : ℕ) (R : ℕ → ℕ) (p q r k : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L → CoversClosed G H →
      A.Good G (R p) (R q) U → 2 ≤ r → 1 ≤ k →
      Selectable H J G.length r k A → Monotone R →
      Request d p q (StockPath.contactCost d)
        (fun x y => Part G J A (selectionCost c r k (L+R p+U)) (budget c r k L R x) (R y)) := by
  obtain ⟨a,b,ht⟩ := planar
  obtain ⟨c,hc⟩ := selection_part
  refine ⟨a+b+c,?_⟩
  intro d G H J A L U R p q r k hd hl hv hg ha hr hk hs hR
  rcases hs with hs|hs
  · have hp : (Compressible (silentSpace H A.waiting) (J \ A.waiting) ∨ rankOn H A.waiting ≤ 2)
        ∨ dimension (silentSpace H A.waiting) ≤ 2 :=
      hs.imp_left Or.inl
    apply (ht G H J A L U R p q hd hl hv hg ha hp hR).map le_rfl
    intro x y h
    exact h.relax (selectionCost.pad hr hk (by omega)) (selectionCost.pad hr hk (by omega)) le_rfl
  have hp := rankOn_le hg.space A.waiting
  obtain ⟨t,h⟩ := hc G A L _ _ _ r k hd hl hv ha hr hk
    (hs.imp (fun h => hp.trans h) (fun h => ⟨hp.trans h.1,h.2⟩))
  have h' : Part G J A (selectionCost c r k (L+R p+U)) (budget c r k L R p) (R q) :=
    ⟨t,licensed_stops _ _ _ _ _ _ _ ha (.inl h.access),h.count,
      fun i _ => h.paid i (Finset.mem_univ _),h.finish⟩
  have h₀ (n) : selectionCost c r k n ≤ selectionCost (a+b+c) r k n :=
    selectionCost.mono (by omega) le_rfl le_rfl le_rfl
  exact fixed (h'.relax (h₀ _) (h₀ _) le_rfl)
    (shrinks _ _ _ _ (budget_mono _ _ _ _ hR) hR)

end Scales
end VASS.Ordinary.Raw.Terminal
