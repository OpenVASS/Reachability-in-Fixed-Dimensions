import Statements.ReadingRules
import Statements.VisitSlices

/-! Coarsen movements at equal positions and split a visit at its
first proper prefix on a low face, if one exists. On unmarked visits
the interior cuts are then unmarked as well. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

def BeforeFace (V : Space d) (T : Finset (Fin d)) (β : ℝ)
    (x : Stock d) (p : List (Stock d)) :=
  ∀ u v, p = u++v → v ≠ [] → ∀ S, ¬ LowFace V T S (x+u.sum) β

def Exposed (V : Space d) (T : Finset (Fin d)) (β : ℝ)
    (x : Stock d) (cs : List (Visit d P)) :=
  ∀ us D vs, cs = us++D::vs →
    (∃ S, LowFace V T S (x+(moves us).sum) β) ∨
    BeforeFace V T β (x+(moves us).sum) D.moves

structure Y0 (V : Space d) (T : Finset (Fin d)) (L M : ℕ) (A β : ℝ)
    (x : Stock d) (cs : List (Visit d P)) : Prop where
  length : cs.length ≤ 2*(L+1)
  start : x ∈ V
  nonneg : 0 ≤ A
  floor : Ledger.Floor T x (moves cs) A
  travel : Ledger.travel T (moves cs) ≤ M*A
  cap : ∀ u, u <+: moves cs → mass T (x+u.sum) ≤ ((2*M+1:ℕ):ℝ)*A
  space : ∀ z ∈ moves cs, z ∈ V
  marked : Exposed V T β x cs

def FaceCut : Prop :=
  ∀ {d P a j L M b : ℕ} (G : List (Arc d)) (C : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (A : ℝ),
    let V := silentSpace H C.waiting
    1 ≤ b → cycleSpace G ≤ H → Visits G C a j cs → PoolsAt G C cs →
    cs.length ≤ L+1 → x ∈ V → Ledger.Paid T x (moves cs) → 0 ≤ A →
    Ledger.Floor T x (moves cs) A → Ledger.travel T (moves cs) ≤ M*A →
    ∃ A' : ℝ, 0 ≤ A' ∧ ∃ ds : List (Visit d P), Visits G C a j ds ∧ PoolsAt G C ds ∧
      Coarsens (moves cs) (moves ds) ∧ ds.length ≤ 2*cs.length ∧
      Ledger.Paid T x (moves ds) ∧ Y0 V T L M A' (A'/b) x ds

def plainCost (c g d L M b : ℕ) :=
  let t := elementary c (d+L) * ((2*M+1)*b) + 1
  (2*((elementary g (d+L)+1)*t)*M+1)*(4*d+2)

def PlainRequest : Prop :=
  ∃ c g, ∀ {d P L M b a j i k e : ℕ} (G : List (Arc d)) (C : Chunk d)
    (H : Space d) (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P))
    (A : ℝ) (μ τ : ℕ → ℕ),
    let V := silentSpace H C.waiting
    1 ≤ b → cycleSpace G ≤ H → SmallSpace H L → rankOn V T = 3 →
    (∃ z ∈ V, Available T z) → (∀ v, G.length ≤ μ v) → (∀ v, BoundUpdates G (μ v)) →
    (∀ v, plainCost c g d L M b ≤ μ v) →
    Visits G C a j cs → Y0 V T L M A (A/b) x cs → Ledger.Paid T x (moves cs) →
    NoFace V T (A/b) x cs → Ask G C T x a j cs μ τ i k e

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
