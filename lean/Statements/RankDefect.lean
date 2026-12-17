import Statements.FullPayment
import Statements.WindowPass

/-! Residual requests after putting every small waiting coordinate
in an exact store. A long graph at the lower of the two ranks need
not have a prescribed conserved level. All constants in the request
are uniform in the dimension and the two ranks. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

/-- Only the run must be retained when the output is lifted through
its bounded portions. No possible private return is needed here. -/
def Reads (G : List (Arc d)) (C : Chunk d) (K : List (Arc d)) :=
  K ⊆ G ∧ C.word ⊆ K ∧ K.length ≤ G.length

/-- The two sources of long graphs and the ordinary short graph. -/
inductive Origin (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L r B : ℕ) : Prop where
  | ordinary : 2*r ≤ dimension H → dimension H ≤ 2*r+1 → G.length ≤ n →
      Origin G H J C n L r B
  | unknown : dimension H = 2*r → n < G.length → Origin G H J C n L r B
  | prescribed (P : ℕ) : dimension H = 2*r+1 → d = 2*r+2 → n < G.length →
      P ≤ n → P ≤ L → Alphabet G P →
      (∀ u v z, C.word = u ++ v → Run G C.start u z → Level H (L+L*L) z.stock) →
      (∃ a : Stocking d, Linear.Bounded B a ∧
        liftMark a ∈ silentSpace H C.waiting ∧ Available (J \ C.waiting) (liftMark a)) →
      Origin G H J C n L r B

/-- Every subgraph containing the word must have a component with
excess rank even after the exact store. The second condition tests the
actual projected rank of the subgraph before the store. -/
structure HardPiece (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L r s h U : ℕ) : Prop where
  good : C.Good G s h U
  waiting : C.waiting ⊆ J
  uncompressed : ¬Compressible (silentSpace H C.waiting) (J \ C.waiting)
  silent : 3 ≤ dimension (silentSpace H C.waiting)
  excess : ∀ K, Reads G C K → ∃ Z, Slot K Z ∧
    r + rankOn (cycleSpace Z.graph) C.after < rankOn (cycleSpace Z.graph) C.waiting
  large : ∀ K, Reads G C K → K.length ≤ n → r+2 ≤ rankOn (cycleSpace K) C.waiting
  noCut : ¬Crosses G H C r (s+L) h

def Reply (G : List (Arc d)) (J : Finset (Fin d)) (C : Chunk d) (E M T : ℕ) :=
  ∃ t, Licensed G C M T t ∧ t.length ≤ M ∧
    (∀ i ∈ J \ C.waiting, ∀ u v, t = u ++ v →
      -(E : ℝ) ≤ (C.start.stock i : ℝ) + billSum u i) ∧
    ∀ i, |(C.start.stock i : ℝ) + billSum t i - C.finish.stock i| ≤ E

def RankRequests : Prop :=
  ∀ b, ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L r s h U : ℕ),
    3 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    Origin G H J C n L r (elementary b (L+s)) → HardPiece G H J C n L r s h U →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Reply G J C (selectionCost c r K (L+s+U)) (selectionCost c r K (L+R x)) (R y)

end VASS.Ordinary.Raw.Terminal.Outer
