import Statements.LetterCut

/-! The same exit cap works when different omitted coordinates use
opposite signs. A coordinate with no pure negative direction is charged
against the upper bound on the net increase of the whole word. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}

variable {cs ds us es : List (Visit d P)} {Ω : Finset (Letter d P)}
    {n : ℕ} {U : ℝ}

def Polar (Ω : Finset (Letter d P)) (R : Finset (Fin d)) (i : Fin d)
    (a : ℝ) (U : ℝ) :=
  (∀ I ∈ Ω, ∀ z, Letter.admits I z → (∀ j ∈ R, z j = 0) → z i ≤ 0) ∨
    (a ≤ U ∧ ∀ I ∈ Ω, ∀ z, Letter.admits I z → (∀ j ∈ R, z j = 0) → 0 ≤ z i)

def PolarCut : Prop :=
  ∃ c, ∀ {d P K a b n : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T R : Finset (Fin d)) (cs : List (Visit d P)) (Ω : Finset (Letter d P))
    (x : Stock d) (B U : ℝ),
    let E := elementary c (d+1+columnBound d P)
    R ⊆ T → Visits G A a b cs → cs.length ≤ n → Greedy.Uses Visit.letter Ω cs →
    PhysicalRetention G A P T K → Ledger.Paid T x (moves cs) →
    (∀ u, u <+: moves cs → mass R (x+u.sum) ≤ B) → 0 ≤ U →
    (∀ i ∈ T \ R, Polar Ω R i ((moves cs).sum i) U) →
    ∀ us C es, cs = us++C::es →
    ∃ q, OfferedList G A C.first C.last q ∧ Budget C.letter C.moves q ∧
      Ledger.Paid T (x+(moves us).sum) q ∧ (∀ i ∈ T, C.moves.sum i - q.sum i ≤ 0) ∧
      16 * travel Finset.univ q ≤ K * (B + d*(U + n*(E*(2*B))))

end VASS.Ordinary.Raw.Terminal.Retain
