import Statements.CutLifts
import Statements.WeightedFilter

/-! A price problem with exact observations on O and prefix
inequalities only on T. Use two signed inequalities for each
observed total. The fee inequalities still control the outside
return and every physical variation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain

variable {d n P : ℕ}

abbrev Charges (d P : ℕ) := Fee d P ⊕ Fin d ⊕ Fin d

def allowed (S : Positions d n P) (D : ℕ) (t : Fin n) (w : List (Arc d)) :=
  ∃ G : List (Arc d), G ⊆ S.graph ∧ G.length ≤ D ∧ ({S with graph := G} : Positions d n P).accepts t w

noncomputable def charges (I : Letter d P) (O : Finset (Fin d)) (p : List (Stock d)) :
    Charges d P → ℝ :=
  Sum.elim (spent I p) (Sum.elim (mask O p.sum) (-(mask O p.sum)))

noncomputable def option (S : Positions d n P) (O T : Finset (Fin d)) (t : Fin n)
    (w : List (Arc d)) : Timeline.Step n (Fin d) (Charges d P) where
  time := t
  change := mask T (liftRow (effect w))
  pay := charges S.letter O [liftRow (effect w)]
  cost := w.length

noncomputable def problem (S : Positions d n P) (D : ℕ) (O T : Finset (Fin d)) (x : Stock d) :
    Job n (Fin d) (Charges d P) where
  start := mask T x
  request := 0
  budget := charges S.letter O (List.ofFn S.old)
  legal z := ∃ w, allowed S D z.time w ∧ option S O T z.time w = z

def coefficient (d P D : ℕ) := rateBound d P D + 16*d*D

structure Realizes {K : Type} [Fintype K] (S : Positions d n P)
    (D : ℕ) (O T : Finset (Fin d)) (x : Stock d)
    (e : K → Timeline.Step n (Fin d) (Charges d P)) (μ : K → ℝ)
    (t : K → Fin n) (w : K → List (Arc d)) (f : Fin n → Stock d) : Prop where
  legal : ∀ k, allowed S D (t k) (w k)
  options : e = fun k => option S O T (t k) (w k)
  offers : ∀ j, S.offers j (f j)
  budget : Budget S.letter (List.ofFn S.old) (List.ofFn f)
  paid : Ledger.Paid T x (List.ofFn f)
  totals : ∀ i ∈ O, (List.ofFn f).sum i = (List.ofFn S.old).sum i
  change : ∀ j i, f j i =
    ∑ k, if t k = j then μ k * liftRow (effect (w k)) i else 0
  stock : ∀ h, (problem S D O T x).stock e μ h =
    mask T (x+((List.ofFn f).take h).sum)

def SignedJob : Prop :=
  ∀ {d n P D : ℕ} (S : Positions d n P) (O T : Finset (Fin d)) (x : Stock d),
    S.Valid → BoundUpdates S.graph D → FL.ShortOffers S D →
    Ledger.Paid T x (List.ofFn S.old) →
    let A := problem S D O T x
    (∀ z, A.legal z → z.Bounded (coefficient d P D)) ∧ Solvable A ∧
    ∀ {K : Type} [Fintype K] (e : K → Timeline.Step n (Fin d) (Charges d P)) (μ : K → ℝ),
      Plan A e μ → ∃ t w f, Realizes S D O T x e μ t w f

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
