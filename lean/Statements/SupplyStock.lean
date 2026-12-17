import Statements.RangeStock
import Statements.AdvanceStock

/-! WA §§6.3–6.4. A range with controlled growth is ready for test
omission. In the other case, reserving a supply and a payment section
leaves only an earlier word with fewer tests on each piece. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

def ratio (c d P n K : ℕ) := elementary c (d+n+columnBound d P) * (n*K+1)

def pieces (d n K L : ℕ) := 2*d*((K*L + requestCost d K n) * K^n) + 1

def SupplyCost : Prop :=
  ∀ c, ∃ a, ∀ d P n K,
    let L := ratio c d P n K
    L + pieces d n K L ≤ elementary a (d+P+n+K)

/-- Each visit breaks into at most B nonempty pieces on fewer tests.
No control states or positions have been changed. -/
def Easy (T : Finset (Fin d)) (B : ℕ) (x : Stock d) (cs : List (Visit d P)) :=
  ∀ us C vs, cs = us ++ C::vs →
    ∃ m ≤ B, Eases T (x+(moves us).sum) C.moves m

/-- Supply starts at the first visit of us. The list ds is the payment
section. All visits from the start of us to the end of vs will be pooled.
The prefix bs is treated recursively at the same cuts with fewer tests. -/
def Supplied (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (B a : ℕ)
    (x : Stock d) (bs us ds vs : List (Visit d P)) :=
  ∃ fs : List (Visit d P), ∃ m b, Visits G A a b fs ∧ Visits G A a b bs ∧
    fs.length = bs.length ∧ fs.map Visit.letter = bs.map Visit.letter ∧
    List.Forall₂ (fun C D => C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter) bs fs ∧
    Easy T B x fs ∧ Assigned Visit.letter Letter.generates (us++ds++vs) m ∧
    Ledger.Paid T x (moves fs++m) ∧ Preserves (moves (bs++us++ds++vs)) (moves fs++m)

def SupplyStock : Prop :=
  ∃ c, ∀ d P n K : ℕ,
    let L := ratio c d P n K
    let B := pieces d n K L
    1 ≤ L ∧ ∀ (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
      (a b : ℕ) (cs vs : List (Visit d P)) (x : Stock d),
      1 ≤ K → T.Nonempty → Retention G A P T K → Visits G A a b (cs++vs) →
      (cs++vs).length ≤ n → Ledger.Paid T x (moves (cs++vs)) →
      Regular T K x (cs++vs) → Range T L x cs vs →
      Easy T B x cs ∨
        ∀ (bs us ds : List (Visit d P)) (Ω : Finset (Letter d P)),
          cs = bs++us++ds → Greedy.Uses Visit.letter Ω (cs++vs) →
          Greedy.Complete Visit.letter Ω T.card us → Greedy.Full Visit.letter Ω ds →
          Supplied G A T B a x bs us ds vs

end Retain
end VASS.Ordinary.Raw.Terminal
