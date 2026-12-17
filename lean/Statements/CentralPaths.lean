import Statements.TerminalPlan

/-! Choose a joint correcting determinant before shortening the
old central walks. Each walk includes its bridge to the next visit.
Only graph sizes and update magnitudes enter the bound. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L B D : ℕ} {G w u v : List (Arc d)} {J : Finset (Fin d)}
  {F : Fin l → Journey d} {Z : Fin (l+1) → ℕ} {t : Fin l → List (Arc d)}
  {A : Spine d l r}


def jointSpace (F : Fin l → Journey d) := ⨆ k, cycleSpace (F k).graph

structure MiddleData (G : List (Arc d)) (J : Finset (Fin d)) (F : Fin l → Journey d)
    (Z : Fin (l+1) → ℕ) (t : Fin l → List (Arc d)) (L : ℕ) : Prop where
  dim : d ≤ L
  count : l ≤ L
  length : G.length ≤ L
  updates : BoundUpdates G L
  support : Supported J (jointSpace F)
  sub : ∀ k, (F k).graph ⊆ G
  small : ∀ k, (F k).graph.length ≤ L
  strong : ∀ k, (F k).instanceOf.stronglyConnected
  beginAt : ∀ k, (F k).start.pc = Z k.castSucc
  paths : ∀ k, Walk G (Z k.castSucc) (t k) (Z k.succ)

structure MiddleBasis (G : List (Arc d)) (J : Finset (Fin d)) (F : Fin l → Journey d)
    (Z : Fin (l+1) → ℕ) (t : Fin l → List (Arc d)) (B D : ℕ) (A : Spine d l r) : Prop where
  node : A.node = Z
  graph : A.graph = fun k => (F k).graph
  valid : A.Valid G J B
  basis : A.Basis D
  space : A.space = jointSpace F
  cover : ∀ k, CoversCycles (F k).graph (A.weighted D k) D
  residue : ∀ k i, (D : ℤ) ∣ effect (t k) i - effect (A.path k) i

def CentralPaths : Prop :=
  ∃ a, ∀ {d l : ℕ} (G : List (Arc d)) (J : Finset (Fin d)) (F : Fin l → Journey d)
    (Z : Fin (l+1) → ℕ) (t : Fin l → List (Arc d)) (L : ℕ),
    MiddleData G J F Z t L → ∃ r D, ∃ A : Spine d l r,
      MiddleBasis G J F Z t (elementary a L) D A

end VASS.Ordinary.Raw.Terminal
