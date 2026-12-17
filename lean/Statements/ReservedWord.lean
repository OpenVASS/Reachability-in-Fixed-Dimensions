import Statements.FormalShare

/-! HR, class X, with the inherited and critical sums of OH.
At a word the outer test count sees the two alphabet parameters.
The fraction and credit parameters occur only in the local bound. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Outer Outer.RankSelection

namespace Reservation

variable {d : ℕ}

def Serves (Z : Reservation d) (G : List (Arc d)) (A : Chunk d)
    (V : Space d) (T : Finset (Fin d)) (x : Stock d) (a b M h N : ℕ) (m : List (Stock d)) :=
  ∃ t, AtPeaks G A M h a b t ∧ t.length ≤ N ∧
    Z.Settles V T m (t.map Site.move) ∧ Ledger.Paid T x (t.map Site.move)

def Plan (Z : Reservation d) (G : List (Arc d)) (A : Chunk d)
    (V : Space d) (T : Finset (Fin d)) (x : Stock d) (a b : ℕ) (m : List (Stock d))
    (c j k L h : ℕ) :=
  NestedWindows d c j k L h (fun M t => Z.Serves G A V T x a b M t (k*M^j) m)

def Inherited (e c j : ℕ) :=
  ∀ {d L a b X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*j+1 →
    b ≤ A.word.length → OfferedList G A a b m → Ledger.Paid T x m →
    Z.Ready G A V T x a b m L → selectionCost e 3 1 L ≤ X →
    Z.Plan G A V T x a b m c j X X h

def LongAt (r c f g : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
      (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Ledger.Paid T x (Retain.moves cs) → Z.Ready G A V T x a b (Retain.moves cs) L →
    Monotone R →
    ∀ p q z, p + Scan.width d (elementary g (d+P+Z.width) + z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      let M := selectionCost f 3 1 (L+R i)
      Z.Plan G A V T x a b (Retain.moves cs) c (r-1) M M (R l)

end Reservation

def ReservedWord : Prop := ∃ c f g, ∀ r, 3 ≤ r → Reservation.LongAt r c f g

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

def EvenFromReserved : Prop :=
  Raw.Terminal.Redemption.ReservedWord → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
