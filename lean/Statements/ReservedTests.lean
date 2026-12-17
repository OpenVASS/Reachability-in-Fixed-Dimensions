import Statements.SplitShare

/-! The failed cumulative test and the short-word branch of the
reserved selection. The failed test consumes one unit of
projected rank while the reserved credit remains the same. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Outer Outer.RankSelection

namespace Reservation

variable {d : ℕ}

def Choice (Z : Reservation d) (G : List (Arc d)) (A : Chunk d)
    (V : Space d) (T : Finset (Fin d)) (x : Stock d) (a b : ℕ) (m : List (Stock d))
    (c j : ℕ) (μ R : ℕ → ℕ) (k n : ℕ) :=
  ∀ p q z, p + Scan.width d (k+z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      Z.Plan G A V T x a b m c j (n*μ (R i)) (μ (R i)) (R l)

def FailedTest : Prop :=
  ∀ {d L a b c e r B M h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)),
    3 ≤ r → Inherited e c (r-1) → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r →
    b ≤ A.word.length → ¬ AllRaised G A B b → OfferedList G A a b m →
    Ledger.Paid T x m → Z.Ready G A V T x a b m L →
    selectionCost e 3 1 (L+L*Store.width B) ≤ M →
    Z.Plan G A V T x a b m c (r-1) M M h

def ShortWord : Prop :=
  ∀ e, ∃ f, ∀ {d L a b c r P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (R : ℕ → ℕ),
    3 ≤ r → Inherited e c (r-1) → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → cs.length ≤ L+1 →
    Ledger.Paid T x (Retain.moves cs) → Z.Ready G A V T x a b (Retain.moves cs) L →
    Monotone R →
    Z.Choice G A V T x a b (Retain.moves cs) c (r-1)
      (fun B => selectionCost f 3 1 (L+B)) R cs.length 1

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
