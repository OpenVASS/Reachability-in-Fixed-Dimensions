import Statements.Axial

/-! Two physical coordinates and one price as integer coordinates
on the cycle space. Erasing cycles also gives a uniform estimate
on arbitrary walks, including runs with different end controls. -/

namespace VASS.Ordinary.Raw

open Linear.Ordered

variable {d : ℕ}

def Axis.Support (A : Axis d) (G : List (Arc d)) (p : Price d) (i j : Fin d) :=
  ∃ c, SimpleCycle G c ∧ A.part p i (effect c) j ≠ 0

structure Chart (d : ℕ) where
  direction : Row d
  stride : Row d
  fee : Row d

structure Chart.Valid (C : Chart d) (G : List (Arc d)) (p : Price d) (i j : Fin d)
    (B : ℕ) : Prop where
  pos : 0 < C.direction j
  along : liftRow C.direction ∈ cycleSpace G
  free : pairing p.row C.direction = 0
  fixed : C.direction i = 0
  small : ∀ l, (C.direction l).natAbs ≤ B
  stride : ∀ l, (C.stride l).natAbs ≤ B
  fee : ∀ l, (C.fee l).natAbs ≤ B
  equation : ∀ z, liftRow z ∈ cycleSpace G → ∀ l, C.direction j * z l =
    C.direction l * z j + C.stride l * z i + C.fee l * pairing p.row z

def ChartRule : Prop :=
  ∀ {d : ℕ} (A : Axis d) (G : List (Arc d)) (p : Price d) (i j : Fin d) (B : ℕ),
    A.Valid G p i B → A.Support G p i j →
    ∃ C : Chart d, C.Valid G p i j (B*(B*B)+B*(B*B))

def ChartUnique : Prop :=
  ∀ {d : ℕ} (C : Chart d) (G : List (Arc d)) (p : Price d) (i j : Fin d) (B : ℕ),
    C.Valid G p i j B → ∀ (q r : ℕ) (u v : List (Arc d)),
    Walk G q u r → Walk G q v r → ReachControl G r q →
    effect u i = effect v i → effect u j = effect v j → cost p.row u = cost p.row v →
    effect u = effect v

def ChartError : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (p : Price d) (i j l : Fin d)
    (a b s t : ℤ) (L : ℕ), d ≤ L → G.length ≤ L → BoundUpdates G L → p.Small L →
    a.natAbs ≤ L → b.natAbs ≤ L → s.natAbs ≤ L → t.natAbs ≤ L →
    (∀ w, SimpleCycle G w →
      a * effect w l = b * effect w j + s * effect w i + t * cost p.row w) →
    ∀ (q r : ℕ) (u : List (Arc d)), Walk G q u r →
    (a * effect u l - (b * effect u j + s * effect u i + t * cost p.row u)).natAbs ≤ elementary c L

def ChartEstimate : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (p : Price d) (i j l : Fin d)
    (a b s t : ℤ) (L : ℕ), d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    Run J.graph J.start J.word J.finish → p.Proper J.graph → p.Small L →
    0 < a → a.natAbs ≤ L → b.natAbs ≤ L → s.natAbs ≤ L → t.natAbs ≤ L →
    (∀ w, SimpleCycle J.graph w →
      a * effect w l = b * effect w j + s * effect w i + t * cost p.row w) →
    (effect J.word l).natAbs ≤ elementary c L *
      (1 + (effect J.word i).natAbs + (effect J.word j).natAbs + p.total J.start J.finish)

end VASS.Ordinary.Raw
