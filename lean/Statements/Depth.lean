import Statements.Ordinary
import Mathlib.Data.Finset.Card

/-!
The small-depth lemma of Appendix A.1 of the three-quarter manuscript.
The sites can attain their peaks at different times. The conclusion
concerns the same target control, with a new marking at that control.
-/

namespace VASS.Ordinary.Depth

variable {d : ℕ}

def length (q V A : ℕ) : ℕ → ℕ
  | 0 => q
  | i+1 => q*(A+V*(length q V A i+1)+1)^(i+1) + 1 + length q V A i

def peak (q V A : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => A + V*(length q V A i+1) + 1

def DataBound (G : List (Arc d)) (Q : Finset ℕ) (V : ℕ) :=
  ∀ a ∈ G, a.src ∈ Q ∧ ∀ i, (a.change i).natAbs ≤ V

def Hits (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (i : Fin d) (T : ℕ) :=
  ∃ u v y, w = u ++ v ∧ Run G x u y ∧ T ≤ y.stock i

def Separate (G : List (Arc d)) (x : Config d) (w : List (Arc d))
    (S : Finset (Fin d)) (T : ℕ) := ∀ i ∈ S, Hits G x w i T

def Deep (A : ℕ) (x : Config d) := ∀ i, A ≤ x.stock i

def Access : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (Q : Finset ℕ) (V A : ℕ), DataBound G Q V →
    ∀ (x y : Config d) (w : List (Arc d)), Run G x w y →
    Separate G x w Finset.univ (peak Q.card V A d) →
    let L := length Q.card V A d
    ∀ x' : Config d, x'.pc = x.pc →
      (∀ i, min (x.stock i) (A+V*L) ≤ x'.stock i) →
    ∃ u z, Run G x' u z ∧ z.pc = y.pc ∧ u.length ≤ L ∧ Deep A z

def Polynomial : Prop :=
  ∀ q V A i, max (length q V A i) (peak q V A i) ≤
    (q+V+A+3)^((i+3)^(i+1)+1)

end VASS.Ordinary.Depth
