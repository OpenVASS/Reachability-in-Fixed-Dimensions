import Statements.ReservedQuiet

/-! The two charges of HR (6), with the unshifted ranks of OH.
Class B returns an ordinary plan even when the tests leave
directions unobserved. Its critical word can use both inherited
rules at the preceding level. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Outer Outer.RankSelection Retain

namespace Plain

def Base : Range := fun j p V T => p + rankOn V T ≤ 2*j

def After : Range := fun r p V T => p + rankOn V T + 1 ≤ 2*r

def Joint (e c j : ℕ) :=
  Inherited Base e c j ∧ Reservation.Inherited e c j

def QuietAt (r c f g w : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (α : ℝ) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → After r (rankOn H A.waiting) V T →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) →
    0 ≤ α → Ledger.Floor T x (moves cs) α →
    Ledger.travel T (moves cs) ≤ (selectionCost w 3 1 L : ℝ)*α → Monotone R →
    ∀ p q z, p + Scan.width d (elementary g (d+P)+z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      let M := selectionCost f 3 1 (L+R i)
      Plan G A T x a b (moves cs) c (r-1) M M (R l)

def Step : Prop :=
  ∃ g, ∀ e w, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c → Joint e c (r-1) → QuietAt r c f g w

def LongStep : Prop :=
  ∃ g, ∀ e, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c → Joint e c (r-1) → LongAt After r c f g

/-- A bounded number of immediate ordinary operations can be
used at the current level in addition to the two earlier rules. -/
def Renewal : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c →
    Joint e c (r-1) → LongAt After r c u s → Reservation.QuietAt r c f g w

def JointInduction : Prop := Step → Renewal → ReservedWord

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

def EvenFromJoint : Prop :=
  Raw.Terminal.Redemption.Plain.Step → Raw.Terminal.Redemption.Plain.Renewal →
    EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
