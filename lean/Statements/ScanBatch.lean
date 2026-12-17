import Statements.PlanarScan
import Statements.RunBand

/-! A family of scans before terminal correction. Each graph may
have its own bound on a single component. The number of scale steps
does not depend on the lengths of the given runs. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered Linear.Grouping

variable {d l r X Y P D U L M B E K h s N a b : ℕ} {F : Journey d} {G w : List (Arc d)}
    {H : Space d} {J W V : Finset (Fin d)} {R : ℕ → ℕ}
    {T : Track d l} {C : Spine d l r} {A : Middle d} {c : ℕ → Row d} {t : List (Site d)}

structure ScanTask (d : ℕ) where
  interval : Journey d
  space : Space d
  active : Finset (Fin d)
  left : Finset (Fin d)
  right : Finset (Fin d)
  component : ℕ

namespace ScanTask

variable (Z : ScanTask d)

structure Valid (L X : ℕ) : Prop where
  used : Used Z.interval L
  space : cycleSpace Z.interval.graph ≤ Z.space
  supported : Supported Z.active Z.space
  small : Z.component ≤ L
  bound : LocalBound Z.interval Z.component
  left : Z.left ⊆ Z.active
  right : Z.right ⊆ Z.active
  first : ∀ i ∈ Z.left, Z.interval.start.stock i ≤ X
  last : ∀ i ∈ Z.right, Z.interval.finish.stock i ≤ X

/-- The cut still identifies the two thin pieces for later stores. -/
def Drop (U : ℕ) :=
  Divided Z.interval Z.active U ∨
    ∃ A : Middle d, A.Cut Z.interval Z.left Z.right U 0 U ∧ cycleSpace A.core.graph < Z.space

def Full (L X Y U M E : ℕ) :=
  ∃ A : Middle d, A.Cut Z.interval Z.left Z.right X Y U ∧ cycleSpace A.core.graph = Z.space ∧
    ∃ l, ∃ T : Track d l, l ≤ Z.interval.graph.length+1 ∧ l ≤ L+1 ∧
      (Z.component = L → Z.interval.instanceOf.stronglyConnected → l = 1) ∧
      T.Realizes Z.interval.graph A.first A.middle A.last Z.space Z.component ∧
      HasScan Z.interval Z.space Z.active Z.left Z.right T Z.component M Y E

end ScanTask

def batchLength (d k : ℕ) := bandLength d k * Scan.width d (k*scanCost d)

def ScanBatch : Prop :=
  ∃ a b, ∀ {I : Type} [Fintype I] {d : ℕ} (Z : I → ScanTask d) (L : ℕ) (R : ℕ → ℕ),
    d ≤ L → StrictMono R → (∀ i, (Z i).Valid L (R 0)) →
    (∀ i, dimension (Z i).space ≤ 5) →
    let n := batchLength d (Fintype.card I)
    let U := R n + L
    (∃ i, (Z i).Drop U) ∨
      ∃ x < n, ∀ i, (Z i).Full L (R x) (R (x+1)) U (elementary a (L+R x)) (elementary b (L+U))

end VASS.Ordinary.Raw.Terminal
