import Statements.VisitWord
import Statements.OmitTests

/-! WA §§6.1 and 6.3. The local cost hypothesis is stated separately
from the result for words of visits. The payment at a reserved section
accounts for all physical coordinates, including those without tests. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

abbrev moves (cs : List (Visit d P)) := cs.flatMap Visit.moves

/-- A residual paid by the same letter, with the full variation budget. -/
def Budget (I : Letter d P) (p q : List (Stock d)) :=
  I.admits (p.sum-q.sum) ∧ Preserves p (q++[p.sum-q.sum])

/-- The entrance cannot be large compared to any intermediate stock. -/
def Protects (T : Finset (Fin d)) (K : ℕ) (x : Stock d) (q : List (Stock d)) :=
  ∀ u, u <+: q → mass T x ≤ K * mass T (x+u.sum)

structure MeetsRequest (T : Finset (Fin d)) (K : ℕ) (x y : Stock d)
    (q : List (Stock d)) : Prop where
  paid : Paid T x q
  exit : ∀ i ∈ T, y i ≤ (x+q.sum) i
  cost : travel T q ≤ K * mass T y
  protect : Protects T K x q

/-- The single-visit hypothesis from WA Lemma 9 with (6.1).
Each new return uses a cut inside the same visit. -/
def Retention (G : List (Arc d)) (A : Chunk d) (P : ℕ) (T : Finset (Fin d)) (K : ℕ) :=
  ∀ C : Visit d P, C.Valid G A → ∀ x y, Paid T x C.moves →
    (∀ i ∈ T, 0 ≤ y i) → (∀ i ∈ T, y i ≤ (x+C.moves.sum) i) →
    ∃ q, OfferedList G A C.first C.last q ∧ Budget C.letter C.moves q ∧ MeetsRequest T K x y q

/-- R is the set of coordinates whose original exits were requested.
On them the unpaid balances are all nonpositive. -/
structure Changes (R : Finset (Fin d)) (cs ds : List (Visit d P)) (r : List (Stock d)) :
    Prop where
  fixed : List.Forall₂ (fun C D => C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter) cs ds
  debts : Assigned Visit.letter Letter.generates cs r
  signs : ∀ v ∈ r, ∀ i ∈ R, v i ≤ 0
  account : Preserves (moves cs) (moves ds ++ r)

def Regular (T : Finset (Fin d)) (K : ℕ) (x : Stock d) (ds : List (Visit d P)) :=
  ∀ us D vs, ds = us ++ D::vs →
    let y := x+(moves us).sum
    Protects T K y D.moves ∧ travel T D.moves ≤ K * mass T (y+D.moves.sum)

/-- (6.4) on an interval beginning at any visit boundary. The first
estimate includes every internal cut, not only visit boundaries. -/
def RegularBounds : Prop :=
  ∀ {d P : ℕ} (T : Finset (Fin d)) (K : ℕ) (x : Stock d)
    (us ds vs : List (Visit d P)), 1 ≤ K → Regular T K x (us++ds++vs) →
    Paid T x (moves (us++ds++vs)) →
    let y := x+(moves us).sum
    (∀ u, u <+: moves ds → mass T y ≤ (K : ℝ)^ds.length * mass T (y+u.sum)) ∧
      mass T y ≤ (K : ℝ)^ds.length * mass T (y+(moves ds).sum)

def RetainStock : Prop :=
  ∀ {d P : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (K : ℕ),
    1 ≤ K → Retention G A P T K →
    ∀ (a b c : ℕ) (cs ds : List (Visit d P)) (Ω : Finset (Letter d P)) (x : Stock d),
      Visits G A a b cs → Visits G A b c ds →
      Greedy.Uses Visit.letter Ω cs → Greedy.Full Visit.letter Ω ds →
      Paid T x (moves cs ++ moves ds) →
      ∃ us r t, Visits G A a b us ∧ Changes T cs us r ∧ Regular T K x us ∧
        Assigned Visit.letter Letter.generates ds t ∧
        Paid T x (moves us ++ t) ∧ Preserves (moves cs ++ moves ds) (moves us ++ t)

end Retain
end VASS.Ordinary.Raw.Terminal
