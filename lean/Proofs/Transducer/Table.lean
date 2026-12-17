import Proofs.Transducer.Code
import Mathlib.Logic.Function.Basic

/-! Assign control locations and physical register numbers to each block.
The interval reserved for a block can be linked to any continuation. -/

namespace VASS.Printer

inductive Ins
  | halt
  | jump (n : ℕ)
  | inc (i n : ℕ)
  | dec (i n : ℕ)
  | branch (i yes no : ℕ) (decr : Bool)
  | read (eof lo hi : ℕ)
  | emit (b : Bool) (n : ℕ)

abbrev Table := ℕ → Ins

def flip : Stack → Stack
  | a::b::x => b::a::x
  | x => x

def Code.size : Code → ℕ
  | .seq p q => p.size + q.size
  | .loop p => 1 + p.size
  | .test p q | .scan p q => 1 + (p.size + q.size)
  | .under p | .swap p | .fresh p => p.size
  | _ => 1

/-- The addresses in L are live. The first spare address is d. -/
def Linked (f : Table) : Code → Stack → ℕ → ℕ → ℕ → Prop
  | .stay, _, _, j, k => f j = .jump k
  | .inc, l, _, j, k => f j = .inc (l.headD 0) k
  | .dec, l, _, j, k => f j = .dec (l.headD 0) k
  | .emit b, _, _, j, k => f j = .emit b k
  | .seq p q, l, d, j, k =>
      Linked f p l d j (j+p.size) ∧ Linked f q l d (j+p.size) k
  | .loop p, l, d, j, k =>
      f j = .branch (l.headD 0) k (j+1) true ∧ Linked f p l d (j+1) j
  | .test p q, l, d, j, k =>
      f j = .branch (l.headD 0) (j+1) (j+1+p.size) false ∧
      Linked f p l d (j+1) k ∧ Linked f q l d (j+1+p.size) k
  | .scan p q, l, d, j, k =>
      f j = .read k (j+1) (j+1+p.size) ∧
      Linked f p l d (j+1) j ∧ Linked f q l d (j+1+p.size) j
  | .under p, l, d, j, k => Linked f p l.tail d j k
  | .swap p, l, d, j, k => Linked f p (flip l) d j k
  | .fresh p, l, d, j, k => Linked f p (d::l) (d+1) j k

def Local (j n : ℕ) (P : Table → Prop) : Prop :=
  ∃ f : Table, ∀ g : Table, (∀ i, j ≤ i → i < j+n → g i = f i) → P g

namespace Local

variable {j n m : ℕ} {P Q : Table → Prop}

theorem single (a : Ins) (j : ℕ) : Local j 1 (fun g => g j = a) :=
  ⟨fun _ => a,fun _ h => h j le_rfl (Nat.lt_succ_self _)⟩

theorem join (h : Local j n P) (e : Local (j+n) m Q) :
    Local j (n+m) (fun g => P g ∧ Q g) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨f',e⟩ := e
  refine ⟨fun i => if i < j+n then f i else f' i, fun g hg => ⟨h g ?_,e g ?_⟩⟩
  · intro i hi hi'
    exact (hg i hi (by omega)).trans (if_pos hi')
  · intro i hi hi'
    exact (hg i (by omega) (by omega)).trans (if_neg (Nat.not_lt.mpr hi))

end Local

theorem local_link (p : Code) (l : Stack) (d j k : ℕ) :
    Local j p.size (fun f => Linked f p l d j k) := by
  induction p generalizing l d j k with
  | stay | inc | dec | emit =>
    simp only [Code.size,Linked]; exact Local.single _ _
  | seq p q i e =>
    simp only [Code.size,Linked]
    exact (i l d j (j+p.size)).join (e l d (j+p.size) k)
  | loop p i =>
    simp only [Code.size,Linked]
    exact (Local.single (.branch (l.headD 0) k (j+1) true) j).join (i l d (j+1) j)
  | test p q i e =>
    simp only [Code.size,Linked]
    exact (Local.single (.branch (l.headD 0) (j+1) (j+1+p.size) false) j).join
      ((i l d (j+1) k).join (e l d (j+1+p.size) k))
  | scan p q i e =>
    simp only [Code.size,Linked]
    exact (Local.single (.read k (j+1) (j+1+p.size)) j).join
      ((i l d (j+1) j).join (e l d (j+1+p.size) j))
  | under p i => exact i l.tail d j k
  | swap p i => exact i (flip l) d j k
  | fresh p i => exact i (d::l) (d+1) j k

theorem link (p : Code) :
    ∃ f : Table, Linked f p [] 0 0 p.size ∧ ∀ i ≥ p.size, f i = .halt := by
  obtain ⟨g,hg⟩ := local_link p [] 0 0 p.size
  exact ⟨fun i => if i < p.size then g i else .halt,
    hg _ (fun i _ hi => if_pos (by omega)), fun _ hi => if_neg (by omega)⟩

end VASS.Printer
