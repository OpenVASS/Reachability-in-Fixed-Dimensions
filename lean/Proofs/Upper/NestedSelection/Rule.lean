import Statements.NestedSelection
import Proofs.Upper.NestedSelection.Enlarge
import Proofs.Upper.DeferredVisits.Theorem

/-! Adjacent deferred lists share the subsequent heights by
adding the test counts. The old visit allowances add exactly. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet
open Budget

variable {d L a b c k n K N M h i j f g p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m m' : List (Stock d)}

theorem covered_stable : Stable (CoveredMoves G A T x a b n m) :=
  fun hM hh h i j hi hj hij => (h i j hi hj hij).relax hM hh (Nat.mul_le_mul_left _ hM)

theorem service_stable :
    Stable (fun N h => Service G A T x a b N h N m) :=
  fun hM hh h => h.relax hM hh hM

def later (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (f r : ℕ) : SelectionRule G A T where
  answer := Later G A T f r
  direct h := NestedWindows.fixed covered_stable h
  relax := by
    intro x a b n M h N t m hM hh hs
    exact NestedWindows.relax hs covered_stable le_rfl (Nat.mul_le_mul_left _ hM) hM hh
  append := by
    intro x a b c n l M h m t hab hbc h₁ h₂
    unfold Later at *
    rw [Nat.add_mul]
    apply (h₁.pair h₂ covered_stable).map
    intro Y H _ _ p i j ha hc hij
    let z := min b j
    have hu := p.1 i z ha (by unfold z;omega) (by unfold z;omega)
    have hv := p.2 z j (min_le_left ..) hc (min_le_right ..)
    rw [Nat.add_mul]
    exact hu.append hv
  transfer := by
    intro x a b n M h m t he _ ht
    apply NestedWindows.map ht
    intro Y H _ _ hp i j hi hj hij
    obtain ⟨l,hl,hn,hp',hx⟩ := hp i j hi hj hij
    exact ⟨l,hl,hn,he.trans hp',hx⟩

theorem later_test (I : Entrances G A L) (T : Finset (Fin d)) (hc : VisitTest G A L μ) :
    SelectionTest (later G A T f r) I μ := by
  refine ⟨hc.increasing,hc.cap,hc.positive,?_⟩
  intro B h a l x cs hv hl hn hf hx hp
  exact (later G A T f r).direct ((immediate_test I T hc).failed hv hl hn hf hx hp)

theorem Later.finish (hs : Later G A T f r x a (b+1) n M h m)
    (hab : a ≤ b) (hr : 2 ≤ r) (hn : n ≤ M) :
    NestedWindows d (f+1+2) r (M*M) M h
      (fun N t => Service G A T x a b N t N m) := by
  apply NestedWindows.relax _ service_stable le_rfl (Nat.mul_le_mul_right _ hn) le_rfl le_rfl
  apply NestedWindows.enlarge hs hr (b := 1) le_rfl service_stable
  intro Y N H hl _ hh hx
  have hy : Y ≤ N := (Nat.le_add_right Y 1).trans ((Budget.grow 2 1 (Y+1)).trans hh)
  have hu : n * Y ≤ N := by
    apply le_trans _ hh
    exact (F_two_mul (hn.trans hl) le_rfl).trans (F_mono _ (Nat.le_add_right ..))
  exact (hx a b le_rfl le_rfl hab).relax hy le_rfl hu

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
