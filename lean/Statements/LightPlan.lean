import Statements.CardSelection

/-! Low waiting rank, few tests and lines with either sign. The
bounds on inherited calls and on words have different cutoffs. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.RankSelection

open Travel Linear Linear.Ordered Linear.Grouping

def Inherited (Q : Range) (e c j : ℕ) :=
  ∀ {d L a b X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)),
    Scene G A H L → Q j (rankOn H A.waiting) (silentSpace H A.waiting) T →
    b ≤ A.word.length → OfferedList G A a b m → Ledger.Paid T x m →
    selectionCost e 3 1 L ≤ X → Plan G A T x a b m c j X X h

def OnWord (Q : Range) (c f g : ℕ) :=
  ∀ {d r L a b P n k : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    3 ≤ r → Scene G A H L → Q r (rankOn H A.waiting) (silentSpace H A.waiting) T →
    d ≤ n → P ≤ L → k ≤ L+1 → (P ≤ n ∨ k ≤ n) →
    Pooled G A a b P k → OfferedList G A a b m → Ledger.Paid T x m → Monotone R →
    ∀ p q z, p + Scan.width d (elementary g n + z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      let M := selectionCost f 3 1 (L+R i)
      Plan G A T x a b m c (r-1) M M (R l)

def LowProjection : Range := fun j p _ _ => p ≤ j+1

def Light : Range := fun j p V T =>
  p ≤ j+1 ∨ p+T.card ≤ 2*j+2 ∨ (rankOn V T ≤ 1 ∧ p+rankOn V T ≤ 2*j+1)

def LightWord : Range := fun r p V T =>
  p ≤ r ∨ p+T.card ≤ 2*r+1 ∨ (rankOn V T ≤ 1 ∧ p+rankOn V T ≤ 2*r)

def LightPlan : Prop :=
  ∃ e b f g, ∀ c, b ≤ c → (∀ j, 2 ≤ j → Inherited Light e c j) ∧ OnWord LightWord c f g

end VASS.Ordinary.Raw.Terminal.Outer.RankSelection
