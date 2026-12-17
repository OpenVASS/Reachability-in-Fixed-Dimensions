import Statements.TerminalPlan
import Statements.Potential

/-! ST §2 on a single original slot. The initial failure has a
graph-only bound. A later gain failure has a bound linear in the
largest revoked marking. The successful case gives a full interval
proposal for any subsequent terminal call. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d n b s L M B D X : ℕ} {G w u v T : List (Arc d)} {x y : Config d}
  {J U V : Finset (Fin d)} {F : Journey d} {C : Fin n → List (Arc d)}
  {A : Spine d 1 n} {c : ℕ → Row d}


def History.one (F : Journey d) : History d 1 :=
  ⟨fun _ => F,fun k => if k.val = 0 then F.start.stock else F.finish.stock⟩

def OnePrice (F : Journey d) (B M : ℕ) :=
  ∃ f, Active (cycleSpace F.graph) f ∧ PriceBound f B ∧ CycleNonnegative F.graph f ∧
    Store.InBox F.graph f M F.start F.word

structure First (F : Journey d) (J U V : Finset (Fin d)) (B : ℕ) (Z : Panel d 1 n) : Prop where
  old : Z.old = F
  space : Z.stem.space = cycleSpace F.graph
  active : Z.active = J
  left : Z.marks false = J \ U
  right : Z.marks true = J \ V
  proposed : ∀ {I : Type} (Y : I → Site d) (s H S : ℕ), B ≤ s → Z.Proposed Y s H S
  actual : ∀ s, B ≤ s → Z.Original (History.one F) s 0

def FirstPanel : Prop :=
  ∃ a, ∀ {d : ℕ} (F : Journey d) (J : Finset (Fin d)) (L : ℕ),
    d ≤ L → Chain.Ready L (.visit F) →
    Supported J (cycleSpace F.graph) → (∃ z ∈ cycleSpace F.graph, Available J z) →
    let B := elementary a L
    (∃ i ∈ J, Limited F.graph F.start F.word i B) ∨
    ∀ (U V : Finset (Fin d)) (X : ℕ), U ⊆ J → V ⊆ J →
      (∀ i ∈ U, F.start.stock i ≤ X) → (∀ i ∈ V, F.finish.stock i ≤ X) →
      OnePrice F B ((X+1)*B) ∨ ∃ n, ∃ Z : Panel d 1 n, First F J U V B Z

end VASS.Ordinary.Raw.Terminal
