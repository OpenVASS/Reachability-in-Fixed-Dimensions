import Statements.TerminalAnswer
import Statements.Chain
import Statements.Inventory

/-! The central list in CT §4. Each fixed path includes the bridge to
the following entrance. Empty cycle positions pad the lists to equal
length. The modulus depends only on the cycle matrix. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

structure Spine (d l r : ℕ) where
  node : Fin (l+1) → ℕ
  graph : Fin l → List (Arc d)
  tour : Fin l → List (Arc d)
  path : Fin l → List (Arc d)
  cycle : Fin l → Fin r → List (Arc d)

variable {d l r D S P R W T Q : ℕ}

namespace Spine

variable (A : Spine d l r)

def matrix (i : Fin d) (a : Fin l × Fin r) := effect (A.cycle a.1 a.2) i

def Basis (D : ℕ) :=
  ∃ (h : ℕ) (a : Fin h → Fin d) (c : Fin h → Fin l × Fin r),
    h ≤ d ∧ 0 < D ∧ D = modulus (columns A.matrix c) a ∧
    columnSpace (columns A.matrix c) = columnSpace A.matrix

structure Valid (G : List (Arc d)) (J : Finset (Fin d)) (S : ℕ) : Prop where
  dim : d ≤ S
  count : l ≤ S
  width : r ≤ S
  updates : BoundUpdates G S
  minors : MinorBound A.matrix S
  sub : ∀ k, A.graph k ⊆ G
  tours : ∀ k, Tour (A.graph k) (A.node k.castSucc) (A.tour k)
  paths : ∀ k, Walk G (A.node k.castSucc) (A.path k) (A.node k.succ)
  cycles : ∀ k j, A.cycle k j = [] ∨ SimpleCycle (A.graph k) (A.cycle k j)
  span : ∀ k, InSpace A.matrix (effect (A.tour k))
  inactive : ∀ k i, i ∉ J →
    effect (A.tour k) i = 0 ∧ ∀ j, effect (A.cycle k j) i = 0
  short : ∀ k, (A.tour k).length ≤ S ∧ (A.path k).length ≤ S ∧
    ∀ j, (A.cycle k j).length ≤ S

def Safe (J : Finset (Fin d)) (x : Stocking d) :=
  ∃ b : Fin (l+1) → Row d, ∀ i ∉ J,
    b 0 i = x i ∧ ∀ k : Fin l,
      b k.succ i = b k.castSucc i + effect (A.path k) i ∧
      (∀ q w, Walk (A.graph k) (A.node k.castSucc) w q →
        0 ≤ b k.castSucc i + effect w i) ∧
      Legal {i} (b k.castSucc) (A.path k)

def target (x y : Stocking d) (i : Fin d) :=
  (y i : ℤ) - x i - ∑ k, effect (A.path k) i

def Compatible (D : ℕ) (x y : Stocking d) :=
  InSpace A.matrix (A.target x y) ∧ ∀ i, (D : ℤ) ∣ A.target x y i

end Spine

def Near (T S Q : ℕ) (x z : Stocking d) :=
  ∀ i, ((x i : ℤ) - (T : ℤ) * z i).natAbs ≤ Q*S^10

def SpineRule : Prop :=
  (∀ {d l r : ℕ} (A : Spine d l r), ∃ D, A.Basis D) ∧
  ∀ {d l r : ℕ} {X Y : Type} [Fintype X] (G : List (Arc d)) (A : Spine d l r)
    (V : Visits X Empty Y d l r) (D P R W S T Q : ℕ) (h v : X → ℕ)
    (n : Fin l → Fin r → ℕ) (z : Fin (l+1) → Stocking d) (x y : Stocking d),
    Scale P R W S Q T → A.Valid G V.active S → A.Basis D →
    (∀ k j i, V.column k j i = (D : ℤ)*effect (A.cycle k j) i) →
    Inner V h v T S Q n z → A.Compatible D x y → A.Safe V.active x →
    Near T S Q x (z 0) → Near T S Q y (z (Fin.last l)) →
    ∃ w, Run G ⟨A.node 0,x⟩ w ⟨A.node (Fin.last l),y⟩ ∧ w.length ≤ T*S^7

end VASS.Ordinary.Raw.Terminal
