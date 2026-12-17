import Statements.TerminalAnswer

/-! The cut of OP §1 for a chain of local linear relations and
ordered intervals. Each relation may use an arbitrary set of
auxiliaries. Each side has its own private movement variables.
The only rows joining the two sides are the level equations. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

structure SideData (d : ℕ) where
  Y : Type
  U : Type
  finY : Fintype Y
  finU : Fintype U
  mark : Finset (Fin d)
  add : Fin d → Y → ℤ
  test : U → (Fin d ⊕ Y) → ℤ
  old : Y → ℝ

attribute [instance] SideData.finY SideData.finU

namespace SideData

variable (B : SideData d)

def shift (x : B.Y → ℝ) : Stock d := Visits.project B.add x

def shifted (a : Stock d) (x : B.Y → ℝ) : Stock d := a + B.shift x

def Initialize (J : Finset (Fin d)) :=
  ∀ a : Stock d, Available B.mark a → ∃ y : B.Y → ℝ,
    Positive B.test (Sum.elim a y) ∧ Available J (B.shifted a y)

end SideData

structure Window (d l r : ℕ) where
  side : Bool → SideData d
  column : Fin l → Fin r → Fin d → ℤ
  active : Finset (Fin d)
  space : Submodule ℝ (Stock d)
  level : Fin d → Fin d → ℤ

structure Assembly (d h : ℕ) where
  gap : Fin (h+1) → Model d
  size : Fin h → ℕ
  width : Fin h → ℕ
  slot : (i : Fin h) → Window d (size i) (width i)

namespace Assembly

open scoped Classical

variable (A : Assembly d h)

def side (i : Fin h) := (A.slot i).side

abbrev Gaps := (j : Fin (h+1)) × (A.gap j).X
abbrev Private := (i : Fin h) × (b : Bool) × (A.side i b).Y
abbrev X := A.Gaps ⊕ A.Private
abbrev Rows := ((j : Fin (h+1)) × (A.gap j).R) ⊕ (Fin h × Fin d)
abbrev Marks := (i : Fin h) × (b : Bool) × (A.side i b).mark
abbrev Tests (i : Fin h) := (b : Bool) × (A.side i b).U

def gapVar (j : Fin (h+1)) (x : (A.gap j).X) : A.X := .inl ⟨j,x⟩

def privateVar (i : Fin h) (b : Bool) (x : (A.side i b).Y) : A.X := .inr ⟨i,b,x⟩

def port (i : Fin h) : Bool → Fin d → A.X
  | false, k => A.gapVar i.castSucc ((A.gap i.castSucc).right k)
  | true, k => A.gapVar i.succ ((A.gap i.succ).left k)

def varAt (i : Fin h) (b : Bool) := Sum.elim (A.port i b) (A.privateVar i b)

/-- Moving a row to the full system also works when two local
readings refer to the same variable. -/
def gather {α β : Type} [Fintype α] (f : α → β) (a : α → ℤ) (j : β) :=
  ∑ i, if f i = j then a i else 0

def unit {α : Type} (i j : α) : ℤ := if i = j then 1 else 0

def row : A.Rows → A.X → ℤ
  | .inl ⟨j,r⟩ => gather (A.gapVar j) ((A.gap j).row r)
  | .inr (i,k) => gather (A.port i false) ((A.slot i).level k) -
      gather (A.port i true) ((A.slot i).level k)

def mark (t : A.Marks) := unit (A.port t.1 t.2.1 t.2.2.val)

def check (i : Fin h) (t : A.Tests i) := gather (A.varAt i t.1) ((A.side i t.1).test t.2)

def endRow (i : Fin h) (b : Bool) (k : Fin d) : A.X → ℤ :=
  unit (A.port i b k) + gather (A.privateVar i b) ((A.side i b).add k)

def level (i : Fin h) : A.Rows → Fin d → ℤ
  | .inl _ => 0
  | .inr (j,k) => if i = j then (A.slot j).level k else 0

def visits (i : Fin h) : Visits A.X Empty (A.Tests i) d (A.size i) (A.width i) where
  L := Empty.elim
  O := A.check i
  left := A.endRow i false
  right := A.endRow i true
  level := Empty.elim
  space := (A.slot i).space
  active := (A.slot i).active
  column := (A.slot i).column

def system : Family (Fin h) A.X A.Rows A.Marks A.Tests d A.size A.width where
  L := A.row
  mark := A.mark
  part := A.visits
  level := A.level

def join {α : Type} (x : (j : Fin (h+1)) → (A.gap j).X → α)
    (y : (i : Fin h) → (b : Bool) → (A.side i b).Y → α) : A.X → α
  | .inl ⟨j,k⟩ => x j k
  | .inr ⟨i,b,k⟩ => y i b k

def original : A.X → ℕ := A.join (fun j => (A.gap j).old) (fun _ _ _ => 0)

def designated : A.X → ℝ :=
  A.join (fun j x => ((A.gap j).old x : ℝ)) (fun i b => (A.side i b).old)

def LevelData :=
  ∀ i, (∀ z : Stock d, z ∈ (A.slot i).space ↔
    ∀ k, evaluate ((A.slot i).level k) z = 0) ∧
    ∀ b y, (A.side i b).shift y ∈ (A.slot i).space

def CutRule : Prop :=
  ∀ {d h : ℕ} (A : Assembly d h), A.LevelData →
    (∀ i b, (A.side i b).Initialize (A.slot i).active) →
    A.system.Initialize ∧
    ∀ w : A.X → ℝ, (∀ x, 0 ≤ w x) →
      ∀ R : ℝ, 0 ≤ R → (∀ j, |evaluate (A.row j) w| ≤ R) → A.system.Separate w R

end Assembly
end
end VASS.Ordinary.Raw.Terminal
