import Statements.Dyadic

/-! The middle traversal for the logarithmic scheduling case. Only
coordinates with two signs require funding. The statement accepts
any set of required guards, to allow removal of redundant guards
on a piece of the visit. -/

namespace VASS.Ordinary.Raw.Dyadic

open Rounding

variable {d : ℕ}

def reserve (k F : ℕ) := depth k F + 3*k*k

def Funded (G : List (Arc d)) (x y : Config d) (S : Finset (Fin d)) (i : Fin d)
    (k F m : ℕ) :=
  ∀ l ∈ S, Floor G x l ∨
    reserve k F ≤ min (x.stock l) (y.stock l) ∧
      (BothSigns G l → l ≠ i → 2^m ≤ F*max (x.stock l) (y.stock l))

def LogTraversal : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (G : List (Arc d)) (x y : Config d)
    (S : Finset (Fin d)) (i : Fin d) (T W : List (Arc d)) (C : I → List (Arc d))
    (n : I → ℕ) (k F m : ℕ),
    0 < k → G.length ≤ k → BoundUpdates G k → Carrier G x.pc i C T k →
    Walk G x.pc W y.pc → W.length ≤ k → (∀ a, SimpleCycle G (C a)) → single C ≤ k →
    total C n ≤ 2^m → Funded G x y S i k F m →
    let N := count (grain k F) m
    (∀ l, (y.stock l : ℤ) = x.stock l + (N : ℤ)*effect T l + volume C n l + effect W l) →
    ∃ w, Walk G x.pc w y.pc ∧ Legal S (fun l => x.stock l) w ∧
      (∀ l, (y.stock l : ℤ) = x.stock l + effect w l) ∧
      w.length = N*T.length + total C n + W.length

end VASS.Ordinary.Raw.Dyadic
