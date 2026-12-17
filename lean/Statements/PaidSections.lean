import Statements.SectionRequest
import Statements.LargePayment

/-! Combine the two passes, the residual decomposition and partial
supply. A projected change can be booked at one chosen pooled position.
When it vanishes on the current tests, no such booking is needed. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P n K E B a b j k l : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {x y z : Stock d} {p q r t f g w m u : List (Stock d)}
    {C : Visit d P} {cs ds es fs us vs : List (Visit d P)} {α s : ℝ}
    {Ω : Finset (Letter d P)}


structure PaidBlock (G : List (Arc d)) (A : Chunk d) (T R D : Finset (Fin d))
    (a b : ℕ) (x : Stock d) (cs us es vs fs : List (Visit d P))
    (m t r : List (Stock d)) : Prop where
  visits : Visits G A a b fs
  aligned : Aligned cs fs
  retained : Ledger.Paid R x (moves fs)
  free : FreeOrder (T \ R) x (moves fs)
  first : Assigned Visit.letter Letter.generates (us++es) m
  last : Assigned Visit.letter Letter.generates vs t
  large : Assigned Visit.letter Letter.generates (cs++us++es) r
  silent : ∀ v ∈ r, ∀ i ∈ D, v i = 0
  zero : ∀ i ∈ R, r.sum i = 0
  account : Preserves (moves (cs++us++es++vs)) (moves fs++m++t++r)
  direct : (∀ i ∈ T, r.sum i = 0) → Ledger.Paid T x (moves fs++m++t)
  reserve : ∀ (u z : List (Stock d)), Preserves r u →
    Ledger.Paid T (x-cushion x r.sum) u → Together m u z →
    Ledger.Paid T x (moves fs++z++t) ∧
      Preserves (moves (cs++us++es++vs)) (moves fs++z++t)
  adjust : ∀ (u z : List (Stock d)), Preserves [r.sum] u → Together m u z →
    Ledger.Paid T x (moves fs++z++t) ∧
      Preserves (moves (cs++us++es++vs)) (moves fs++z++t)

def PaidSections : Prop :=
  ∃ c c', ∀ {d P n a b j k l K : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T R D : Finset (Fin d)) (x : Stock d) (cs us es vs : List (Visit d P))
    (Ω : Finset (Letter d P)) (s α : ℝ),
    let E := elementary c (d+n+columnBound d P)
    let B := elementary c' (d+n+columnBound d P)
    let F := smallFee d n K E
    let J := ((requestCost d K n + F:ℕ):ℝ) + F
    let h := x+(moves (cs++us++es)).sum
    1 ≤ K → PhysicalRetention G A P R K → D ⊆ R → R ⊆ T →
    Visits G A a b cs → Visits G A b j us → Visits G A j k es → Visits G A k l vs →
    (cs++us++es++vs).length ≤ n → Ledger.Paid T x (moves (cs++us++es++vs)) →
    Greedy.Uses Visit.letter Ω (cs++us) → Greedy.Uses Visit.letter Ω vs →
    Greedy.Complete Visit.letter Ω T.card us → Greedy.Full Visit.letter Ω es →
    0 ≤ α → α ≤ 1 → 0 ≤ s → Ceiling D x (cs++us++es) s →
    mass R x ≤ s → mass R h ≤ s →
    (∀ i ∈ T \ R, J*s + α*h i ≤ x i ∧ 2*(J*s) + α*h i ≤ h i) →
    (∀ i ∈ R \ D, ∃ ys, ys <+: vs ∧ B * (B*(F:ℝ)+1)*s ≤ α * (h+(moves ys).sum) i) →
    ∃ fs m t r, PaidBlock G A T R D a b x cs us es vs fs m t r

end VASS.Ordinary.Raw.Terminal.Retain
