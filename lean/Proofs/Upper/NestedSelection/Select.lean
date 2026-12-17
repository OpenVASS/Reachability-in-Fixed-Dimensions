import Proofs.Upper.NestedSelection.Rule
import Proofs.Upper.RankThreeFloor.Theorem
import Proofs.Upper.SparePayment.Floor

/-! A single lower test schedule yields a request at any depth
at least two. Its answer may be fixed throughout subsequent levels. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j f g p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m m' : List (Stock d)}

variable {X s : ℕ}

theorem later_of_selects
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hx : X+s ≤ M)
    (hsel : ∀ R : ℕ → ℕ, Monotone R →
      Selects G A T x a b m (fun v => selectionCost f r 1 (X+s+v)) R X 1) :
    Later G A T f r x a (b+1) n M h m := by
  apply (NestedWindows.step hr).mpr
  intro R p q z hR _ hw
  have he : X ≤ n*M := (show X ≤ M by omega).trans (Nat.le_mul_of_pos_left _ hn)
  obtain ⟨u,v,hwin,hs⟩ := hsel R hR p q z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right he z)) p).trans hw)
  rw [one_mul] at hs
  refine ⟨u,v,hwin,NestedWindows.fixed covered_stable ?_⟩
  intro i j hi hj _
  have hl := selectionCost.mono (le_refl f) (le_refl r) (le_refl 1)
    (Nat.add_le_add_right hx (R u))
  exact (hs.mono hi (by omega)).relax hl le_rfl (hl.trans (Nat.le_mul_of_pos_left _ hn))

theorem quiet_input (hq : Quiet T n K D x cs) (hk : 1 ≤ K) (hn : cs.length ≤ n)
    (hv : Visits G A a b cs) (hcs : cs ≠ []) (hp : Ledger.Paid T x (moves cs))
    (he : travelFactor d n K D ≤ X) :
    ∃ t α, b = t+1 ∧ a ≤ t ∧ t ≤ A.word.length ∧ OfferedList G A a t (moves cs) ∧
      0 ≤ α ∧ Ledger.Floor T x (moves cs) α ∧ travel T (moves cs) ≤ (X : ℝ)*α := by
  have ha := hv.nonnil hcs
  have ht := hv.source ha
  obtain ⟨α,hα,hfloor,hm⟩ := hq.control hp hk hn
  have hl : b ≤ A.word.length + 1 := by
    clear ht hq hp hn hm hfloor ha
    induction hv with
    | nil => contradiction
    | @cons C j cs h₁ h₂ ih =>
      by_cases h : cs = []
      · subst cs;rw [end_eq h₂ (.nil _)];exact Nat.succ_le_succ h₁.end_le
      exact ih h
  exact ⟨b-1,α,by omega,by omega,by omega,ht,hα,hfloor,
    hm.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hα)⟩

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
