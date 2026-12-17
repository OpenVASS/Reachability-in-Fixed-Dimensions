import Statements.BandPosition

/-! WA E.5. A shorter position (including empty padding) has no free
coordinates or offers. The incoming debit may have either sign on
free coordinates. The peak bound applies to every intermediate cut. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

variable {d : ℕ}

def Place.Ready (E : Band) (G : List (Arc d)) (S : Finset (Fin d)) (k p : ℕ)
    (x : Row d) (w : List (Arc d)) (q : ℕ) (X : Place d) :=
  (w.length = E.length ∧ X.Valid E G S k p x w q) ∨
    (w.length < E.length ∧ X.free = ∅ ∧ X.pool = 0)

def Place.Allows (X : Place d) (E : Band) (G : List (Arc d))
    (S : Finset (Fin d)) (as : List (Action d)) :=
  as.length ≤ E.requests ∧
    ∀ a ∈ as, a.Valid G (S \ X.free) ∧ a.pattern ∈ X.pool ∧ a.copiesUsed ≤ E.copies

def Place.Safe (X : Place d) (E : Band) (S : Finset (Fin d)) (δ : Row d) :=
  (∀ i ∈ S, (δ i).natAbs ≤ E.budget) ∧ ∀ i ∈ S \ X.free, δ i ≤ 0

def PositionEdit : Prop :=
  ∀ {d : ℕ} (E : Band) (G : List (Arc d)) (S : Finset (Fin d)) (k p : ℕ)
    (x : Row d) (w : List (Arc d)) (q M : ℕ) (X : Place d)
    (as : List (Action d)) (δ : Row d),
    BoundUpdates G E.edge → Walk G p w q → Legal S x w → Below S x w M →
    X.Ready E G S k p x w q → X.Allows E G S as → X.Safe E S δ →
    ∃ y, Walk G p y q ∧ Legal S (x-δ) y ∧ Below S (x-δ) y (M + 2*E.budget) ∧
      (∀ i ∈ S \ X.free, effect y i = effect w i) ∧ (y ++ as.flatMap Action.erased).Perm w

end VASS.Ordinary.Travel.Pricing.Tiles
