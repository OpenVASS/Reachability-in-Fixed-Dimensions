import Statements.CompleteSections

/-! A marked word and the trials allowed on it. A gap starts at a
representative and ends just before the next representative of that type.
A trial uses the first position of a suffix with several complete sections.
On failure it retains the original prefix through that position. -/

namespace VASS.Linear.Greedy.Marks

variable {X A I : Type}

def Absent (mark : X → Finset A) (a : A) (w : List X) :=
  ∀ x ∈ w, a ∉ mark x

def Gap (mark : X → Finset A) (a : A) (w : List X) :=
  ∃ x t, w = x::t ∧ a ∈ mark x ∧ Absent mark a t

def Only (mark : X → Finset A) (S : Finset A) (w : List X) :=
  ∀ x ∈ w, mark x ⊆ S

def Marked (mark : X → Finset A) (a : A) (gs : List (List X)) :=
  ∀ g ∈ gs, Gap mark a g

/-- The gap label may record sets of letters and all threshold
comparisons on an interval. Its value is fixed before the trial. -/
inductive Schedule (mark : X → Finset A) (label : A → List X → I) (k : ℕ) :
    List X → ℕ → Prop
  | plain {w} : Only mark ∅ w → Schedule mark label k w 1
  | single (x) : Schedule mark label k [x] 1
  | join {u v m n} : Schedule mark label k u m → Schedule mark label k v n →
      Schedule mark label k (u++v) (m+n)
  | trial {a gs x t hs S n} :
      Marked mark a (gs++(x::t)::hs) →
      Uses (label a) S (gs++(x::t)::hs) →
      Blocks (label a) S (k+1) ((x::t)::hs) →
      Schedule mark label k (t++hs.flatten) n →
      Schedule mark label k (gs.flatten ++ x::(t++hs.flatten)) (n+1)
  | widen {w m n} : Schedule mark label k w m → m ≤ n → Schedule mark label k w n

def step (k m : ℕ) := 2*(2*k+4)^(m+1)+2
def count (k m h : ℕ) := step k m ^ h

def MarkSchedule : Prop :=
  ∀ {X A I : Type} [Fintype A] [Fintype I] (mark : X → Finset A)
    (label : A → List X → I) (k : ℕ) (w : List X),
    Schedule mark label k w (count k (Fintype.card I) (Fintype.card A))

end VASS.Linear.Greedy.Marks
