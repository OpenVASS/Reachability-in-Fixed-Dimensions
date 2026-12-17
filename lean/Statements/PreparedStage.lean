import Statements.GroupTable

/-! CI §4. A stage of WA C.11 uses a structural row count and
a structural number of successive calls. Its basis and numerical
bounds are uniform over lengths, bases and precision. -/

namespace VASS.Ordinary.Travel.Pricing.CI

def slots (i : ℕ) := (i+1+1)^(i+1+1)

def rows (i j : ℕ) := slots i + (i+1+i+j)*slots i

def calls (i : ℕ) := 3*(slots i+1)+3

def start (k i L B C E M : ℕ) : Data :=
  { Data.initial k i L C E M with space := B }

structure ReadyStage (d k i j L B z : ℕ) (S : Shorten.Setup) : Prop where
  space : nextSpace (i+1) L S ≤ z
  stage : ∀ C, z ≤ C → ∀ E, 1 ≤ E → ∀ M,
    Stage (start k i L B C E M) S d i j z

def PreparedStage : Prop :=
  ∃ a, ∀ d k q x i j L B, d ≤ q → q ≤ x → i ≤ q → j ≤ q → L ≤ x → B ≤ x →
    ∀ f, Enough a f → ShortAt d k (elementary a q) f →
      ∃ S, ReadyStage d k i j L B (f^[calls i] x) S

end VASS.Ordinary.Travel.Pricing.CI
