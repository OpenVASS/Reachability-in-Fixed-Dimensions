import Statements.SplitRequest

/-! Retain the initial visits and pool the two following sections.
All assignments still use the letters and boundaries of the old word.
The lists p and q together pay the small part, while r is large. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

def Aligned (cs ds : List (Visit d P)) :=
  List.Forall₂ (fun C D => C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter) cs ds

structure Sections (G : List (Arc d)) (A : Chunk d) (T R : Finset (Fin d))
    (n K E a b : ℕ) (x : Stock d) (α : ℝ) (cs vs es ds : List (Visit d P))
    (f g p q r : List (Stock d)) : Prop where
  visits : Visits G A a b ds
  aligned : Aligned cs ds
  supply : Assigned Visit.letter Letter.generates vs f
  payment : Assigned Visit.letter Letter.generates es g
  early : Assigned Visit.letter Letter.generates (cs++vs) p
  late : Assigned Visit.letter Letter.generates es q
  large : Assigned Visit.letter Letter.generates (cs++vs++es) r
  paid : Ledger.Paid T x (moves ds++f++g)
  signs : ∀ v ∈ p, ∀ i ∈ R, v i ≤ 0
  balance : ∀ k, ∀ i ∈ R, 0 ≤ (x+(moves ds++f).sum) i + (g.take k).sum i +
    p.sum i + (q.take k).sum i
  silent : ∀ v ∈ r, ∀ i ∈ R, v i = 0
  zero : ∀ i ∈ T, r.sum i = 0
  small : travel Finset.univ (p++q) ≤ smallFee d n K E * α
  cost : travel Finset.univ (moves ds++f++g++p++q) ≤
    ((requestCost d K n + smallFee d n K E:ℕ):ℝ)*α
  account : Preserves (moves (cs++vs++es)) (moves ds++f++g++p++q++r)
  regular : Regular T K x ds

def SectionRequest : Prop :=
  ∃ c, ∀ {d P n a b j k K : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T R : Finset (Fin d)) (x : Stock d) (cs vs es : List (Visit d P)) (α : ℝ),
    let E := elementary c (d+n+columnBound d P)
    1 ≤ K → PhysicalRetention G A P T K → R ⊆ T →
    Visits G A a b cs → Visits G A b j vs → Visits G A j k es →
    (cs++vs++es).length ≤ n → Ledger.Paid T x (moves (cs++vs++es)) →
    0 ≤ α → Ceiling R x (cs++vs++es) α → mass T x ≤ α →
    mass T (x+(moves (cs++vs++es)).sum) ≤ α →
    ∃ ds f g p q r, Sections G A T R n K E a b x α cs vs es ds f g p q r

end VASS.Ordinary.Raw.Terminal.Retain
