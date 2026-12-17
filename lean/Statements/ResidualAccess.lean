import Statements.DeepSplit
import Mathlib.Data.Int.ModEq

/-! Fixed access with prescribed residues (ST Section 2.1).
The modulus is supplied before choosing the threshold. -/

namespace VASS.Ordinary.Access

variable {d : ℕ}

def Neutral (D : ℕ) (w : List (Arc d)) := ∀ i, effect w i ≡ 0 [ZMOD (D : ℤ)]

def Shorten : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (Q : Finset ℕ) (D : ℕ),
    0 < D → (∀ a ∈ G, a.src ∈ Q) →
    ∀ p q w, Walk G p w q →
    ∃ u, Walk G p u q ∧ u.length ≤ Q.card*D^d ∧
      ∀ i, effect u i ≡ effect w i [ZMOD (D : ℤ)]

/-- Cost allowance for the return and the residue corrections. -/
def extra (q d D : ℕ) := q + (D-1)*(q*D^d+q)

def FixedAccess : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (Q : Finset ℕ) (V D H : ℕ),
    Depth.DataBound G Q V → 0 < D →
    let B := extra Q.card d D
    let A := H + V*B
    ∀ (x y : Config d) w, Run G x w y → ReachControl G y.pc x.pc →
    Depth.Separate G x w Finset.univ (Depth.peak Q.card V A d) →
    ∃ u z, Run G x u z ∧ z.pc = x.pc ∧ Neutral D u ∧ Depth.Deep H z ∧
      u.length ≤ Depth.length Q.card V A d + B

def ClosedEnds (A : Instance d) (D H L : ℕ) :=
  (∃ u z, Run A.graph A.source u z ∧ z.pc = A.source.pc ∧ Neutral D u ∧
    Depth.Deep H z ∧ u.length ≤ L) ∧
  (∃ v z, Run A.graph z v A.target ∧ z.pc = A.target.pc ∧ Neutral D v ∧
    Depth.Deep H z ∧ v.length ≤ L)

def Split : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (D H : ℕ), 0 < D →
    ReachControl A.graph A.target.pc A.source.pc → Reachable A →
    let L := elementary c (A.size+D+H)
    (∃ i n, Eliminate.BoundedRun A i L n) ∨ ClosedEnds A D H L

end VASS.Ordinary.Access
