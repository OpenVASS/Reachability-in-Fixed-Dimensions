import Statements.SuffixPayment

/-! Nested plans for successive requests against the same suffix.
The share and site coefficient are chosen before the inner heights.
The actual payments may depend on those later heights. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection

variable {d P : ℕ}

def PayService (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (m : List (Stock d)) (ds : List (Visit d P)) (α : ℝ) (M h N : ℕ) :=
  ∃ t, AtPeaks G A M h a b t ∧ t.length ≤ N ∧
    Payment T ds α m (t.map Site.move) ∧ Ledger.Paid T x (t.map Site.move)

def PlanFor (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (m : List (Stock d)) (ds : List (Visit d P)) (α : ℝ) (c j k L h : ℕ) :=
  NestedWindows d c j k L h (fun M t => PayService G A T x a b m ds α M t (k*M^j))

def SuffixPlan : Prop :=
  (∀ {d P a b i l c j k n L h : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (x : Stock d) (p q : List (Stock d)) (cs : List (Visit d P)) (α β : ℝ),
    i ≤ l → 0 ≤ α → 0 ≤ β →
    PlanFor G A T x a i p cs α c j k L h →
    PlanFor G A T (x+p.sum) l b q cs β c j n L h →
    PlanFor G A T x a b (p++q) cs (α+β) c j (k+n) L h) ∧
  (∀ {d P a b i l c j k L h : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (T R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (cs : List (Visit d P))
    (F : Visit d P) (α : ℝ),
    Visits G A i l cs → F ∈ cs → 0 ≤ α → R ⊆ T → rankOn V R = rankOn V T →
    FreeOrder (T \ R) x p → ((deposit T F).part α).Plan G A V R x a b p c j k L h →
    PlanFor G A T x a b p cs α c j k L h) ∧
  (∀ {d P a b c j k L h : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (x : Stock d) (p : List (Stock d)) (F : Visit d P) (ds : List (Visit d P)) (α : ℝ),
    1 ≤ L → P+visitCap d P P ≤ L → Visits G A F.first (b+1) (F::ds) →
    AllRaised G A h F.last → 0 ≤ α → α ≤ 1 → Ledger.Paid T x (p++moves (F::ds)) →
    PlanFor G A T x a F.first p (F::ds) α c j k L h →
    Plan G A T x a b (p++moves (F::ds)) c j (k+(F::ds).length) L h)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
