import Statements.Equations
import Statements.Grouping

/-! GC §3. One small common normal suffices throughout a group.
The reading and level bounds allow the original prices to be much
larger than the individual graph data. -/

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ}

def SmallEffects (Z : Set (Stock d)) (M : ℕ) :=
  ∀ v ∈ Z, ∃ a : Price d, PriceBound a M ∧ liftRow a = v

def generatorSize (d M N : ℕ) := 2*(d*(N*M)*M)

def readingSize (d M N E B : ℕ) := d*N*E + d*(N*M)*(B + d*B*E)

def representativeSize (d M N E Q : ℕ) := E + (Q + d*N*E)*M

def Within (r : Stock d) (E : ℕ) := ∀ i, |r i| ≤ E

def WallGenerators : Prop :=
  ∀ {d : ℕ} (H : Space d) (f : Price d) (M N : ℕ),
    SmallSpace H M → Active H f → PriceBound f N →
    SmallSpace (wall H f) (generatorSize d M N)

def GroupNormal : Prop :=
  ∀ {d : ℕ} (H : Space d) (Z : Set (Stock d)) (f : Price d) (M : ℕ),
    SmallSpace H M → Z ⊆ H → SmallEffects Z M → Active H f → Full H Z f →
    ∃ u : Price d, PriceBound u (minorSize d M) ∧ Active H u ∧ Aligned H u f ∧
      wall H u = wall H f ∧ SmallSpace (wall H u) (generatorSize d M (minorSize d M))

def CommonReading : Prop :=
  ∀ {d : ℕ} (H : Space d) (f u : Price d) (M N E B : ℕ),
    SmallSpace H M → Active H u → Aligned H u f → PriceBound u N → PriceBound f B →
    (∀ v ∈ H, 0 ≤ evaluate f v → 0 ≤ evaluate u v) ∧
    ∀ x, Level H E x → (read f x).natAbs ≤ B →
      (read u x).natAbs ≤ readingSize d M N E B

/-- Intersect every old level with every extra stored value.
The equivalence is exact, including for vectors off the old level. -/
def NewLevels : Prop :=
  ∀ {d : ℕ} (H : Space d) (u : Price d) (M N : ℕ),
    SmallSpace H M → Active H u → PriceBound u N →
    ∃ T : Stock d → ℤ → Stock d,
      (∀ r z x, x - T r z ∈ wall H u ↔ x-r ∈ H ∧ evaluate u x = z) ∧
      ∀ E Q r z, Within r E → z.natAbs ≤ Q →
        Within (T r z) (representativeSize d M N E Q)

end VASS.Linear.Grouping
