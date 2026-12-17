import Statements.StoredLevels
import Statements.HigherRequests
import Statements.UniformRoom

/-! A long chunk with a prescribed level. The projected rank is measured
after storing the rows which stay small throughout the chunk. The
initial projected rank may exceed the predecessor index by several
units. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

structure KernelFrame (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (A : Chunk d) (P L r s h U b : ℕ) : Prop where
  good : A.Good G s h U
  waiting : A.waiting ⊆ J
  level : ∀ u v z, A.word = u ++ v → Run G A.start u z → Level H (L+L*L) z.stock
  uncompressed : ¬Compressible (silentSpace H A.waiting) (J \ A.waiting)
  residual : rankOn (silentSpace H A.after) A.waiting = r+1
  silent : dimension (silentSpace H A.waiting) = 3
  signs : ∃ a : Stocking d, Linear.Bounded (elementary b (L+s)) a ∧
    liftMark a ∈ silentSpace H A.waiting ∧ Available (J \ A.waiting) (liftMark a)
  letters : Alphabet G P

def KernelRate (d r b c g : ℕ) : Prop :=
  ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L P s h U : ℕ),
    2 ≤ r → d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L →
    cycleSpace G ≤ H → SmallSpace H L → Supported J H →
    KernelFrame G H J A P L r s h U b → NoOpposite G A.after →
    Priced G J A n L r s h U c g

def KernelRoom (d r : ℕ) : Prop :=
  ∀ b, ∃ c g, KernelRate d r b c g

def UniformKernelRoom : Prop :=
  ∀ b, ∃ c g, ∀ {d r : ℕ}, 3 ≤ r → KernelRate d r b c g

/-- Restrict the uniform payment to a family of dimension pairs.
A singleton family provides the individual fixed-dimension result. -/
def RoomFamily (Q : ℕ → ℕ → Prop) : Prop :=
  ∀ b e, ∃ f g u, ∀ {d r : ℕ}, Q d r →
    ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ) (m : List (Stock d)),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 2 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    ActualLedger G H C (elementary e (L+U)) m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Payment G J C (elementary u (L+U)) (selectionCost f r K (L+s+R x)) (R y) m

end VASS.Ordinary.Raw.Terminal.Outer
