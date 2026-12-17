import Statements.Funding

/-! A map of physical guards into groups. Each original stock
times a positive factor is a new stock plus a nonnegative state
offset and a nonnegative slack shared between the two ports.
The slack need not be bounded. -/

namespace VASS.Ordinary.Raw

structure GuardMap (d : ℕ) where
  index : Fin d → Fin d
  weight : Fin d → ℕ
  offset : ℕ → Stocking d
  update : Arc d → Row d

namespace GuardMap

variable {d : ℕ} (f : GuardMap d)

def edge (a : Arc d) : Arc d := ⟨a.src,a.dst,f.update a⟩

structure Sound (G : List (Arc d)) : Prop where
  positive : ∀ i, 0 < f.weight i
  fixed : ∀ i, f.index (f.index i) = f.index i
  unused : ∀ a ∈ G, ∀ i, f.index i ≠ i → f.update a i = 0
  step : ∀ a ∈ G, ∀ i, f.update a (f.index i) + f.offset a.dst i =
    (f.weight i : ℤ) * a.change i + f.offset a.src i

def Ties (s : Stocking d) (x X : Config d) :=
  x.pc = X.pc ∧ ∀ i, f.weight i * x.stock i =
    X.stock (f.index i) + f.offset x.pc i + s i

def Tight (s : Stocking d) :=
  ∀ p i, ∃ j, f.index j = f.index i ∧ f.offset p j + s j = 0

def Simulates : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (f : GuardMap d) (s : Stocking d)
    (x X : Config d), f.Sound G → f.Ties s x X →
    (f.Tight s → ∀ w y, Run G x w y →
      ∃ Y, Run (G.map f.edge) X (w.map f.edge) Y ∧ f.Ties s y Y) ∧
    (∀ u y Y, Run (G.map f.edge) X u Y → f.Ties s y Y →
      ∃ w, Run G x w y ∧ w.map f.edge = u)

def RankEquality : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (f : GuardMap d), f.Sound G →
    cycleRank (G.map f.edge) = cycleRank G

end GuardMap
end VASS.Ordinary.Raw
