import Statements.Ports
import Proofs.Upper.Linear.Directions

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

theorem positive (s : Chain d) : 0 < s.size := by
  induction s with
  | visit | bridge => exact Nat.zero_lt_one
  | join s r hs _ => exact Nat.add_pos_left hs _

theorem Exec.weaken (h : s.Exec x y t) (he : t ≤ k) : s.Exec x y k := by
  cases s with
  | visit J =>
    obtain ⟨u,hu,hl⟩ := h
    exact ⟨u,hu,hl.trans he⟩
  | bridge => exact ⟨h.1.trans he,h.2⟩
  | join =>
    obtain ⟨z,m,n,hg,hf,hl⟩ := h
    exact ⟨_,_,_,hg,hf,hl.trans he⟩

namespace Model

variable (M : Model d)

structure Valid (s : Chain d) (B T : ℕ) : Prop where
  cols : Fintype.card M.X ≤ 5*B*s.size
  rows : Fintype.card M.R + d ≤ 5*B*s.size
  coeff : Fits B M.row
  rhs : SmallReadings B M.row M.old
  start : M.input M.old = s.first
  finish : M.output M.old = s.last
  restore : ∀ v t, 0 < t → M.Same v → Bounded (t*t) v → M.Large B T t v →
    s.Exec (M.input v) (M.output v) (B*t*t*s.size)

end Model

def one {I : Type} [DecidableEq I] (i j : I) : ℤ := if j = i then 1 else 0

theorem one_fits {I : Type} [DecidableEq I] (i j : I) (hb : 0 < B) :
    (one i j).natAbs ≤ B := by
  unfold one
  split
  · exact hb
  · exact Nat.zero_le _

theorem read_one {I : Type} [DecidableEq I] [Fintype I] (i : I) (v : I → ℕ) :
    Linear.read (one i) v = (v i : ℤ) := by simp [one,Linear.read]

theorem read_pair {I K : Type} [Fintype I] [Fintype K] (a : I → ℤ) (b : K → ℤ)
    (v : I ⊕ K → ℕ) :
    Linear.read (Sum.elim a b) v = Linear.read a (v ∘ Sum.inl) + Linear.read b (v ∘ Sum.inr) := by
  simp [Linear.read,Fintype.sum_sum_type]

theorem read_neg {I : Type} [Fintype I] (a : I → ℤ) (v : I → ℕ) :
    Linear.read (-a) v = -Linear.read a v := by simp [Linear.read,Finset.sum_neg_distrib]

theorem read_nil {I : Type} [Fintype I] (v : I → ℕ) :
    Linear.read 0 v = 0 := by simp [Linear.read]

end VASS.Ordinary.Raw.Chain
