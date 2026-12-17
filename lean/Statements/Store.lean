import Statements.Paths

/-!
Storing a bounded linear reading in finite control. The physical
updates stay unchanged. Control numbers encode the old control and
a signed value in the interval [-B,B].
-/

namespace VASS.Ordinary.Store

variable {d : ℕ}

def width (B : ℕ) := 2*B + 1

def pack (B p : ℕ) (r : ℤ) := width B * p + (r+B).toNat

def control (B n : ℕ) := n / width B

def value (B n : ℕ) : ℤ := (n % width B : ℕ) - (B : ℤ)

def liftConfig (f : Row d) (B : ℕ) (x : Config d) : Config d :=
  ⟨pack B x.pc (Linear.read f x.stock),x.stock⟩

def project (B : ℕ) (a : Arc d) : Arc d := ⟨control B a.src,control B a.dst,a.change⟩

def liftArc (f : Row d) (B : ℕ) (a : Arc d) (r : ℤ) : Arc d :=
  ⟨pack B a.src r,pack B a.dst (r+pairing f a.change),a.change⟩

def edges (f : Row d) (B : ℕ) (a : Arc d) : List (Arc d) :=
  (List.range (width B)).filterMap fun (k : ℕ) =>
    let r := (k : ℤ) - B
    if (r+pairing f a.change).natAbs ≤ B then some (liftArc f B a r) else none

def product (G : List (Arc d)) (f : Row d) (B : ℕ) : List (Arc d) :=
  G.flatMap (edges f B)

/-- Every prefix, including the empty word, satisfies the bound. -/
def InBox (G : List (Arc d)) (f : Row d) (B : ℕ) (x : Config d) (w : List (Arc d)) :=
  ∀ u v y, w = u ++ v → Run G x u y → (Linear.read f y.stock).natAbs ≤ B

def ProductCorrect : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (f : Row d) (B : ℕ) (x y : Config d) (w : List (Arc d)),
    Run G x w y ∧ InBox G f B x w ↔
    (Linear.read f x.stock).natAbs ≤ B ∧
    ∃ u, Run (product G f B) (liftConfig f B x) u (liftConfig f B y) ∧ u.map (project B) = w

/-- Injectivity in each product SCC, including in subgraphs.
The hypothesis is only a weak sign on the simple cycles. -/
def InjectiveComponents : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (f : Row d), CycleNonnegative G f →
    ∀ (B : ℕ) (H : List (Arc d)), H ⊆ product G f B →
    ∀ p q, SameComponent H p q → control B p = control B q → p = q

/-- A list independent of the capacity and the price row contains
all simple cycle effects needed for every restricted product. -/
def Catalogue : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)), ∃ C : List (Row d),
    C.length ≤ (G.length+1)^G.length ∧
    (∀ v ∈ C, ∃ w, SimpleCycle G w ∧ effect w = v) ∧
    ∀ (f : Row d), CycleNonnegative G f →
    ∀ (B : ℕ) (H : List (Arc d)), H ⊆ product G f B →
    ∀ w, SimpleCycle H w → effect w ∈ C ∧ cost f w = 0

end VASS.Ordinary.Store
