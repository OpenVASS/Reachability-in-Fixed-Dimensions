import Proofs.Upper.TrackRows.Keys

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {y : Layout.Key s O → ℝ}

namespace Track

abbrev Slots (s : Span) (K : Type) := ↥s.times × K

def terms (X : Track d I J K O) (s : Span) (a : Slots s K) :=
  (X a.1.val).term a.2

def frames (X : Track d I J K O) (s : Span) (a : Slots s K) :=
  (X a.1.val).frame a.2

def weights (X : Track d I J K O) (s : Span) (a : Slots s K) :=
  (X a.1.val).weight a.2

noncomputable def columns (X : Track d I J K O) (G : Layout O) (s : Span)
    (a : Slots s K) := G.put s a.1.val ((X a.1.val).copy a.2)

def rebuild (F : Slots s K → Frame I) (t : ℕ) (a : K) : Frame I :=
  if h : t ∈ s.times then F (⟨t,h⟩,a) else ⟨0,0⟩

def whenAt (a : Slots s K) := a.1.val

theorem slot_sum [Fintype K] (s : Span) (f : ℕ → K → ℝ) :
    (∑ a : Slots s K, f a.1.val a.2) = s.total (fun t => ∑ a, f t a) := by
  rw [Fintype.sum_prod_type,total,sum_subtype s.times (fun _ => Iff.rfl)]

variable [Fintype I] [Fintype K]

theorem sum_costs (X : Track d I J K O) (s : Span) :
    (∑ a, X.weights s a * Shorten.costs (X.terms s) a) = X.cost s :=
  slot_sum s (fun t a => (X t).weight a * Shorten.costs (X t).term a)

theorem sum_wear (X : Track d I J K O) (s : Span) (E : ℕ) :
    (∑ a, X.weights s a * wear (X.terms s a) (X.frames s a) E) = X.measure s E :=
  slot_sum s (fun t a => (X t).weight a * wear ((X t).term a) ((X t).frame a) E)

theorem sum_deviation (X : Track d I J K O) (s : Span) (F : Slots s K → Frame I) :
    (∑ a, X.weights s a * (F a).error (changeOf (X.terms s a))) =
    (X.refine (rebuild F)).deviation s := by
  rw [deviation,← slot_sum]
  exact sum_congr rfl fun a _ => by simp [refine,Moment.refine,rebuild,a.1.property,terms,weights]

theorem flow_column (X : Track d I J K O) (G : Layout O) (s : Span)
    (i : O) (l : Fin (s.hi+1)) :
    flow (X.terms s) (X.columns G s) (X.weights s) (i,l) =
    s.total fun t => if l = (G.key s t i).2 then (X t).change i else 0 := by
  let f (t : ℕ) (a : K) := (X t).weight a *
    evaluate (G.put s t ((X t).copy a) (i,l)) (changeOf ((X t).term a))
  change (∑ a : Slots s K, f a.1.val a.2) = _
  rw [slot_sum]
  apply sum_congr rfl
  intro t _
  by_cases h : l = (G.key s t i).2
  · simp [f,Layout.put,h,Moment.change,flow]
  · simp [f,Layout.put,h,evaluate]

end Track

end VASS.Ordinary.Travel.Pricing
