import Statements.Annihilator
import Statements.FixedInput

/-! One prepared interval between two low-rank gaps. Both forms
of the interval give the same local interface to the joint solver.
Only the modulus, a clipped lower bound and the level readings
are required on the replacement ports. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Finset

noncomputable section

variable {d l r D L B M S P R W Q T c p q : ℕ} {G : List (Arc d)} {J U : Finset (Fin d)}
  {A : Spine d l r} {x y u v : Stocking d} {f : ℕ → Row d} {E F : End d}

inductive Sides (d : ℕ)
  | fixed (L B : ℕ) (E F : End d)
  | scanned (U V : Finset (Fin d)) (s t : List (Slice d))

structure Panel (d l r : ℕ) where
  old : Journey d
  stem : Spine d l r
  active : Finset (Fin d)
  potential : ℕ → Row d
  period : ℕ
  ends : Sides d

namespace Sides

def movement : Sides d → Bool → Stock d
  | .fixed .., _ => 0
  | .scanned _ _ s t, b => if b then Slice.total t else Slice.total s

def reference : Sides d → Bool → Row d
  | .fixed .., _ => 0
  | .scanned _ _ s t, b => if b then Slice.reference t else Slice.reference s

def waiting : Sides d → Bool → Finset (Fin d)
  | .fixed _ _ E F, b => if b then F.small else E.small
  | .scanned U V _ _, b => if b then V else U

def Design (J : Finset (Fin d)) (x y : Stocking d) (a : ℝ) : Sides d → Prop
  | .fixed .. => True
  | .scanned _ _ s t => Slice.Design J a (fun i => x i) s ∧ Slice.Design J a (fun i => y i) t

def Ready (G : List (Arc d)) (A : Spine d l r) (J : Finset (Fin d)) (a b : Config d)
    (c M W S Q T D : ℕ) : Sides d → Prop
  | .fixed L B E F =>
    a.pc = A.node 0 ∧ b.pc = A.node (Fin.last l) ∧ L ≤ 2^M ∧ B ≤ 2^M ∧
      FixedInput G J a.pc L B D a.stock E ∧ FixedInput (back G) J b.pc L B D b.stock F
  | .scanned U V s t =>
    s.length ≤ M ∧ t.length ≤ M ∧ (∀ i ∈ U, a.stock i ≤ 2^M) ∧ (∀ i ∈ V, b.stock i ≤ 2^M) ∧
      Route G J c M W S Q T D a.pc (A.node 0) U (fun i => a.stock i) s ∧
      Route (back G) J c M W S Q T D b.pc (A.node (Fin.last l)) V (fun i => b.stock i) t

end Sides

namespace Panel

def room (M : ℕ) := 8*scanSize (ticketSize M)
def floor (M : ℕ) := 2^(2*M+1)

def Allows (M D : ℕ) (x u : Stocking d) :=
  (∀ i, min (x i) (floor M) ≤ u i) ∧ Spine.Residue D x u

variable (I : Panel d l r)

def left := I.old.start.stock
def right := I.old.finish.stock
def marks (b : Bool) := I.active \ I.ends.waiting b

structure Ready (c M W S Q T : ℕ) : Prop where
  dim : d ≤ M
  length : l ≤ M
  width : r ≤ M
  run : Run I.old.graph I.old.start I.old.word I.old.finish
  valid : I.stem.Valid I.old.graph I.active (2^M)
  basis : I.stem.Basis I.period
  levels : I.stem.Potential I.old.graph I.potential
  norm : ∀ p i, (I.potential p i).natAbs ≤ 2^M
  base : Spine.Floor I.active I.potential I.old.start.pc I.left
  records : I.stem.Recorded I.period I.left I.right (I.ends.reference false) (I.ends.reference true)
  sides : I.ends.Ready I.old.graph I.stem I.active I.old.start I.old.finish c M W S Q T I.period

def window (B : Bool → SideData d) (F : Fin d → Row d) : Window d l r :=
  ⟨B,I.stem.weighted I.period,I.active,I.stem.space,F⟩

def Solved {X : Type} (B : SideData d) (h : X → ℕ) (T Q : ℕ) (u z : Stocking d) :=
  ∃ (e : B.Y → X) (a : Stocking d), Function.Injective e ∧
    (∀ i, ((u i : ℤ) - (T : ℤ)*a i).natAbs ≤ Q) ∧ B.Solution a (h ∘ e) z

def Use (B : Bool → SideData d) (F : Fin d → Row d) (M S Q T : ℕ) :=
  ∀ {X Y : Type} [Fintype X] (V : Visits X Empty Y d l r) (h v : X → ℕ)
    (n : Fin l → Fin r → ℕ) (z : Fin (l+1) → Stocking d) (x y : Stocking d),
    V.column = I.stem.weighted I.period → V.active = I.active → (∑ j, h j) ≤ S →
    Inner V h v T S Q n z → Allows M I.period I.left x → Allows M I.period I.right y →
    Spine.SameLevel F I.left I.right x y →
    Solved (B false) h T Q x (z 0) → Solved (B true) h T Q y (z (Fin.last l)) →
    Connects I.old x y (T*S^145)

structure Built (B : Bool → SideData d) (F : Fin d → Row d) (M S Q T : ℕ) : Prop where
  levels : I.stem.Levels I.old.graph I.active F I.potential I.period (2^M) (2^M)
  mark : ∀ b, (B b).mark = I.marks b
  span : ∀ b y, (B b).shift y ∈ I.stem.space
  init : ∀ b, (B b).Initialize I.active
  old : ∀ b j, 0 ≤ (B b).old j
  shift : ∀ b, (B b).shift (B b).old = I.ends.movement b
  tests : ∀ a, I.ends.Design I.active I.left I.right a → ∀ b j,
    -a ≤ evaluate ((B b).test j)
      (Sum.elim (fun i => ((if b then I.right else I.left) i : ℝ)) (B b).old)
  vars : ∀ b, Fintype.card (B b).Y ≤ room M ∧ Fintype.card (B b).U ≤ room M
  adds : ∀ b, Fits (2^(room M)) (B b).add
  fits : ∀ b, Fits (2^(room M)) (B b).test
  use : I.Use B F M S Q T

def Build : Prop :=
  ∃ c, ∀ {d l r : ℕ} (I : Panel d l r) (P R M W S Q T : ℕ),
    Scale P R W S Q T → W ≤ 2^M → room M ≤ P → I.Ready c M W S Q T →
    ∃ B F, I.Built B F M S Q T

end Panel
end
end VASS.Ordinary.Raw.Terminal
