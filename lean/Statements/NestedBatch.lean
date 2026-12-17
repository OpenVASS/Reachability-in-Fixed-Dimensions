import Statements.NestedScan

/-! A simultaneous scan of all current jobs and one inherited
request. Its answer is passed to the next lower pair. The constant
b allows a fixed elementary cost at the base of the induction. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

def childLimit (b k M : ℕ) := max (elementary b M) (twoCalls k M)

def Joint {I : Type} {d : ℕ} (Z : I → ScanTask d) (X N : ℕ)
    (Q : ℕ → ℕ → Prop) (B K : ℕ) :=
  Q B K ∧ ∀ i, (Z i).Full X B K N B N

def NestedPaced (top : Bool) (r k a f b : ℕ) :=
  ∀ {I : Type} [Fintype I] {d v X n z : ℕ} (P : Journey d → Prop) (e : Entry)
    (J : I → Job d) (Q : ℕ → ℕ → Prop),
    (top = true → d = r+2) → d ≤ X → d ≤ n → e.Fits X → e.cap ≤ n →
    Fintype.card I ≤ n → (∀ i, (J i).tier ≠ .original) →
    (∀ i, Good top r v P e X (J i)) →
    let N := scanPrice a k n X
    Stable Q → z ≤ n*n → NestedWindows d f k z X N Q →
    (∃ i, Low (J i).visit (J i).active ((J i).inlet X) ((J i).outlet X) N) ∨
    (∃ i, ((J i).task e X).Drop N) ∨
    ∃ M, X ≤ M ∧ childLimit b k M ≤ N ∧
      NestedWindows d f (k-1) (M*M) M (childLimit b k M)
        (Joint (fun i => (J i).task e X) X N Q)

def BatchPairs (D : ℕ → Prop) :=
  ∀ b, ∃ f a l, NestedPaced false 4 2 l f b ∧
    ∀ k, 3 ≤ k → D k → ∀ top, NestedPaced top (2*k) k a f b

def BatchThree := BatchPairs (fun r => r = 3)

def BatchAll := BatchPairs (fun _ => True)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
