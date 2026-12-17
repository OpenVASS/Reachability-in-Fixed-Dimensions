import Statements.MixedScan
import Statements.PlanarPart

/-! The comparison needed from a selection. The movement list
precedes the choice of modulus, check size and final peak height.
Both selections with inserted circuits and selections on the
original run can be used, in any order along one sweep. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d n k p q r l L M V h s U B E D S T N : ℕ} {G w u v : List (Arc d)}
    {x y z : Config d} {J W K F : Finset (Fin d)} {A : Chunk d} {a : Arc d}
    {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
    {Z : MovementPlan d} {m : List (MovementPlan d)} {cs : List (Chunk d)}

structure Licensed (G : List (Arc d)) (A : Chunk d) (L h : ℕ) (t : List (Site d)) : Prop where
  sites : ∀ Y ∈ t, Y.Ready L ∧ Y.graph ⊆ G ∧ Y.test = A.waiting
  stops : ∀ D S T, 0 < D → T ≤ h → ∃ C w, CheckList.Released C G A w t D S T

def LicensedStops : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (t : List (Site d))
    (s h U L : ℕ), A.Good G s h U →
    (Staged G A L t ∨ AtCuts G A L h 0 A.word.length t) → Licensed G A L h t

structure LicensedSide (G : List (Arc d)) (J : Finset (Fin d)) (x y : Config d)
    (cs : List (Chunk d)) (M B N h : ℕ) (m : List (MovementPlan d)) : Prop where
  parts : m.map MovementPlan.part = cs
  placed : ∀ Z ∈ m, Licensed G Z.part M h Z.sites
  count : (m.flatMap MovementPlan.sites).length ≤ d*B
  ready : ∀ Y ∈ m.flatMap MovementPlan.sites, Y.Ready M
  tests : MovementPlan.Tests J N (liftMark x.stock) m
  finish : ∀ i, |(x.stock i : ℝ) + billSum (m.flatMap MovementPlan.sites) i - y.stock i| ≤ N

def LicensedProposal : Prop :=
  ∀ {I : Type} {d : ℕ} (G : List (Arc d)) (J W : Finset (Fin d))
    (R : I → Site d) (x y : Config d) (w : List (Arc d))
    (cs : List (Chunk d)) (m : List (MovementPlan d))
    (s h U L B N H S D : ℕ), W ⊆ J → d ≤ s → d*B ≤ s → 0 < D →
    G.length * D^d ≤ s → BoundUpdates G s → s ≤ S → H ≤ h →
    Sweep G s h U W x w y cs → LicensedSide G J x y cs L B N h m →
    ContainsSites R (m.flatMap MovementPlan.sites) →
    ∃ u, SideFit G J W R x w y s H S D N u

def LicensedInput : Prop :=
  ∃ a, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U M B N : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    (∃ m, LicensedSide F.graph J F.start A.first A.left M B N h m) →
    (∃ n, LicensedSide (back F.graph) J F.finish A.last A.right M B N h n) →
    HasScan F H J W V T P (elementary a (L+X+M+B)) h (L+N)

end VASS.Ordinary.Raw.Terminal
