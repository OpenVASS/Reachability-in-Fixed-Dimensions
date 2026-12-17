import Statements.EvenCandidates
import Proofs.Upper.EvenMachine.Tables
import Proofs.Upper.EvenMachine.Encoding
import Proofs.Upper.Measure

/-! Choose the two tables independently, with the same base
and lengths. The edge list is preserved position by position. -/

namespace VASS.Ordinary.EvenMachine

variable {d m b z y t s : ℕ} {A : Instance d} {x : Config d}
    {a : Arc d} {w : Word} {p : List (Arc d)}

def fields (x : Config d) : Fin (d+1) → ℕ := Fin.cases x.pc x.stock

theorem row_eq (i : ℕ)
    (h : ∀ j : Fin (d+1), table b (d+1) z i j = fields x j) :
    row d b z i = x := by
  cases x with
  | mk pc stock =>
    unfold row
    congr 1
    · exact h 0
    · funext j
      exact h j.succ

theorem fields_lt (hp : x.pc < b) (hs : ∀ i, x.stock i < b) :
    ∀ j, fields x j < b :=
  Fin.cases hp hs

def leftPart (a : Arc d) : Config d := ⟨a.src,fun i => (a.change i).toNat⟩
def rightPart (a : Arc d) : Config d := ⟨a.dst,fun i => (-(a.change i)).toNat⟩

theorem arc_eq (h : row d b z (t+1) = leftPart a)
    (g : row d b y (t+1) = rightPart a) : arcAt d b z y t = a := by
  cases a with
  | mk src dst change =>
    unfold arcAt
    congr 1
    · exact congrArg Config.pc h
    · exact congrArg Config.pc g
    · funext i
      have e : table b (d+1) z (t+1) (i.val+1) = (change i).toNat :=
        congrFun (congrArg Config.stock h) i
      have f : table b (d+1) y (t+1) (i.val+1) = (-(change i)).toNat :=
        congrFun (congrArg Config.stock g) i
      rw [e,f]
      omega

theorem store_rows (hb : 0 < b) (xs : Fin m → Config d)
    (hc : ∀ i, (xs i).pc < b) (hs : ∀ i j, (xs i).stock j < b) :
    ∃ z < (b^(d+1))^m, ∀ i : Fin m, row d b z i = xs i := by
  obtain ⟨z,hz,h⟩ := table_exists hb (fun i => fields (xs i))
    (fun i => fields_lt (hc i) (hs i))
  exact ⟨z,hz,fun i => row_eq _ (h i)⟩

theorem store_input (hA : A.size ≤ s) (hx : x.size ≤ A.size)
    (g : Arc d → Config d)
    (hp : ∀ a ∈ A.graph, (g a).pc < 2^A.size)
    (hs : ∀ a ∈ A.graph, ∀ i, (g a).stock i < 2^A.size) :
    ∃ z < tableLimit d A.graph.length (2^s), row d (2^s) z 0 = x ∧
      ∀ i : Fin A.graph.length, row d (2^s) z (i.val+1) = g (A.graph.get i) := by
  let xs : Fin (A.graph.length+1) → Config d := Fin.cases x (fun i => g (A.graph.get i))
  have h : 2^A.size ≤ 2^s := Nat.pow_le_pow_right (by decide) hA
  have h₁ : ∀ i, (xs i).pc < 2^s := by
    apply Fin.cases
    · exact (A.endpoint_pc hx).trans_le h
    · exact fun i => (hp _ (List.get_mem ..)).trans_le h
  have h₂ : ∀ i j, (xs i).stock j < 2^s := by
    apply Fin.cases
    · exact fun j => (A.endpoint_lt hx j).trans_le h
    · exact fun i j => (hs _ (List.get_mem ..) j).trans_le h
  obtain ⟨z,hz,e⟩ := store_rows (by exact Nat.pow_pos (by decide)) xs h₁ h₂
  exact ⟨z,hz,e 0,fun i => e i.succ⟩

end VASS.Ordinary.EvenMachine
