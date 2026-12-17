import Statements.Hierarchy
import Statements.VASS

namespace VASS

def State.number : State → ℕ
  | .entry => 0
  | .exit => 1
  | .wire i => 4*(i+1)
  | .left x => 4*x.number+2
  | .right x => 4*x.number+3

def UnitOp.number {d : ℕ} : UnitOp (Fin d) → ℕ
  | .inc i => 2*i.val
  | .dec i => 2*i.val+1

def fields {d : ℕ} (G : Graph (Fin d)) : List ℕ :=
  G.flatMap fun e => [e.src.number,e.op.number,e.dst.number]

/-- Each edge is three unary fields, each terminated by one. -/
def edgeWord {d : ℕ} (G : Graph (Fin d)) : Word :=
  (fields G).flatMap fun n => List.replicate n false ++ [true]

def serialize {d : ℕ} (G : Graph (Fin d)) : ℕ := encode (edgeWord G)

end VASS
