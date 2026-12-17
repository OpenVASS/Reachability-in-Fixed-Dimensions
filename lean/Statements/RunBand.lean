import Statements.ScanPair

/-! Use one band for a finite family of intervals with both
orientations. Its length depends only on the dimension and the
number of intervals. The magnitude of a walk or a stock does
not affect the number of scale steps. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


def bandLength (d k : ℕ) := Scan.width d ((d+d)*k)

def RunBand : Prop :=
  ∀ {I : Type} [Fintype I] {d : ℕ} (F : I → Journey d) (J W V : I → Finset (Fin d))
    (R : ℕ → ℕ) (L : ℕ),
    StrictMono R →
    (∀ i, Run (F i).graph (F i).start (F i).word (F i).finish ∧ BoundUpdates (F i).graph L) →
    (∀ i, W i ⊆ J i ∧ V i ⊆ J i) →
    (∀ i, ∀ j ∈ W i, (F i).start.stock j ≤ R 0) →
    (∀ i, ∀ j ∈ V i, (F i).finish.stock j ≤ R 0) →
    let b := bandLength d (Fintype.card I)
    let U := R b + L
    (∃ i, Divided (F i) (J i) U) ∨
    ∃ l < b, ∀ i, ∃ A, Middle.Cut A (F i) (W i) (V i) (R l) (R (l+1)) U ∧
      Thin (F i).graph (J i) (F i).start A.before U ∧
      Thin (F i).graph (J i) A.last A.rest U

end VASS.Ordinary.Raw.Terminal
