import Statements.Reported

/-! One elementary estimate before testing any peak part. All
the reading estimates are uniform in the old errors. The coefficient
is fixed together with the scale and the required height. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel

variable {d h l s k K a b c M N P R W S Q T D E m : ℕ}

structure Resources where
  M : ℕ
  R : ℕ
  W : ℕ
  S : ℕ
  Q : ℕ
  T : ℕ
  N : ℕ

namespace Resources

variable (A : Resources)

def height := Part.ceiling A.S A.M A.W

def Offers (F : Journey d) := ∃ B : Model d, B.Ports F A.M A.R A.N

def Lists (Y : Site d) :=
  ∃ (n : ℕ) (B : Pool d n) (x : Row d), Ticket Y B x A.M A.S A.T A.Q

structure Valid (s c K : ℕ) : Prop where
  size : s ≤ A.M
  native : elementary c (s+s+s) ≤ A.W
  fits : A.W ≤ 2^A.M
  positive : 0 < A.N
  scale : ∃ P, Lineup.threshold A.M ≤ P ∧ Scale P A.R A.W A.S A.Q A.T
  bounded : A.M + A.R + A.W + A.S + A.Q + A.T + A.N ≤ K
  peaks : A.height ≤ K
  marks : Lineup.markLimit A.M A.R ≤ K
  rates : Lineup.priceLimit A.M ≤ K
  length : ∀ h ≤ A.M, Lineup.lengthBound h A.M A.N A.S A.T ≤ K
  prices : ∀ d ≤ A.M, ∀ l ≤ A.M, ∀ E,
    Panel.limit d l A.M A.R E ≤ K*(1+E)
  store : ∀ d ≤ A.M, ∀ l ≤ A.M, ∀ E, ∀ m ≤ 2^A.M,
    Panel.boxSize d l A.M A.R E m ≤ K*(1+E)

end Resources

def TerminalScale : Prop :=
  ∀ c, ∃ a, ∀ {I J : Type} [Fintype I] [Fintype J] {d : ℕ}
    (F : I → Journey d) (Y : J → Site d) (s : ℕ),
    0 < s → d ≤ s → Fintype.card I ≤ s → Fintype.card J ≤ s →
    (∀ i, Ready s (.visit (F i)) ∧ cycleRank (F i).graph ≤ 3) →
    (∀ j, (Y j).Ready s) →
    ∃ A : Resources, A.Valid s c (elementary a s) ∧
      (∀ i, A.Offers (F i)) ∧ ∀ j, A.Lists (Y j)

end VASS.Ordinary.Raw.Terminal
