import Statements.SelectedSide

/-! A sweep can have a mixture of direct placements and
comparisons with inserted release circuits. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L U B M N E X s h D S T p q : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W V F : Finset (Fin d)} {A : Chunk d} {a : Arc d} {H : Space d}
  {t us vs : List (Site d)} {Y : Site d} {cs : List (Chunk d)}
  {Z : MovementPlan d} {m n : List (MovementPlan d)} {α : Stock d}

def StagedProposal : Prop :=
  ∀ {I : Type} {d : ℕ} (G : List (Arc d)) (J W : Finset (Fin d))
    (R : I → Site d) (x y : Config d) (w : List (Arc d))
    (cs : List (Chunk d)) (m : List (MovementPlan d))
    (s h U L B N H S D : ℕ), W ⊆ J → d ≤ s → d*B ≤ s → 0 < D →
    G.length * D^d ≤ s → BoundUpdates G s → s ≤ S → H ≤ h →
    Sweep G s h U W x w y cs → StagedSide G J x y cs L B N m →
    ContainsSites R (m.flatMap MovementPlan.sites) →
    ∃ u, SideFit G J W R x w y s H S D N u

def StagedInput : Prop :=
  ∃ a, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U M B N : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    (∃ m, StagedSide F.graph J F.start A.first A.left M B N m) →
    (∃ n, StagedSide (back F.graph) J F.finish A.last A.right M B N n) →
    HasScan F H J W V T P (elementary a (L+X+M+B)) h (L+N)

def MixedScan : Prop :=
  ∃ a b, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    MixedParts H J A.left → MixedParts H J A.right →
    HasScan F H J W V T P (elementary a (L+X)) h (elementary b (L+X+U))

def RankFourScan : Prop :=
  ∃ a b, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    dimension H ≤ 4 →
    HasScan F H J W V T P (elementary a (L+X)) h (elementary b (L+X+U))

end VASS.Ordinary.Raw.Terminal
