import Statements.SupportedMiddle

/-! Cycle spaces of subgraphs with a common local bound. The catalogue
is chosen before the stored graph, the cut and the component route.
Only drift across components uses the whole support size. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

/-- The basis vectors themselves are effects of simple cycles of the
given subgraph. The cube merely supplies a shared list of labels. -/
structure SpanLabel (C : Finset (Stock d)) (G : List (Arc d)) (b : Finset (Stock d)) : Prop where
  listed : b ⊆ C
  actual : (b : Set (Stock d)) ⊆ Journey.effects G
  card : b.card = cycleRank G
  independent : LinearIndepOn ℝ id (b : Set (Stock d))
  spans : Submodule.span ℝ (b : Set (Stock d)) = cycleSpace G

structure SpanCatalogue (d L : ℕ) (C : Finset (Stock d)) (S : ℕ → Finset (Space d)) : Prop where
  size : C.card ≤ (2*(L*L)+1)^d
  count : ∀ r, (S r).card ≤ C.card.choose r
  subgraph : ∀ (F : Journey d), LocalBound F L → ∀ G, G ⊆ F.graph →
    Journey.effects G ⊆ C ∧ SmallSpace (cycleSpace G) (L*L) ∧
    (∃ b, SpanLabel C G b) ∧ cycleSpace G ∈ S (cycleRank G)

/-- One bounded row for each possible codimension-one subspace of H.
The row identifies relative affine levels even when their offsets are large. -/
structure WallLabel (H K : Space d) (f : Row d) (L : ℕ) : Prop where
  active : Active H f
  bound : PriceBound f (minorSize d (L*L))
  space : wall H f = K
  relative : ∀ x y : Stock d, x-y ∈ K ↔ x-y ∈ H ∧ evaluate f x = evaluate f y
  recover : ∀ M E B x, SmallSpace H M → Level H E x → (read f x).natAbs ≤ B →
    Level K (representativeSize d M (minorSize d (L*L)) E B) x

structure WallMenu (H : Space d) (S : Finset (Space d)) (N : Finset (Row d)) (L : ℕ) : Prop where
  size : N.card ≤ S.card
  valid : ∀ f ∈ N, wall H f ∈ S ∧ WallLabel H (wall H f) f L
  unique : ∀ f ∈ N, ∀ g ∈ N, wall H f = wall H g → f = g
  covers : ∀ K ∈ S, SmallSpace K (L*L) → K ≤ H → dimension K + 1 = dimension H →
    ∃ f ∈ N, WallLabel H K f L

/-- The control potential is fixed by the support and its original
entry control. The walk and run equations apply at arbitrary ports. -/
structure WallTransport (G : List (Arc d)) (p : ℕ) (f : Row d) (L : ℕ) (P : ℕ → ℤ) : Prop where
  zero : P p = 0
  bound : ∀ q, (P q).natAbs ≤ d * (minorSize d (L*L) * (G.length*L))
  walk : ∀ i w j, Walk G i w j → cost f w = P j - P i
  within : ∀ i j, SameComponent G i j → (P j - P i).natAbs ≤ L * (d * (minorSize d (L*L) * L))
  run : ∀ x w y, Run G x w y → read f y.stock - P y.pc = read f x.stock - P x.pc

def MiddleCatalogue : Prop :=
  ∀ d L, ∃ C S, SpanCatalogue d L C S ∧
    ∀ H : Space d, ∃ N, WallMenu H (S (dimension H - 1)) N L ∧
      ∀ (F : Journey d) (A : Middle d) (M : ℕ), LocalBound F L → CoreData F A H M →
        cycleSpace A.core.graph = H ∨
        (∀ G, G ⊆ A.core.graph → cycleRank G + 2 ≤ dimension H) ∨
        (cycleRank A.core.graph + 1 = dimension H ∧
          ∃ f ∈ N, WallLabel H (cycleSpace A.core.graph) f L ∧
            ∃ P, WallTransport A.core.graph A.first.pc f L P)

end VASS.Ordinary.Raw.Terminal
