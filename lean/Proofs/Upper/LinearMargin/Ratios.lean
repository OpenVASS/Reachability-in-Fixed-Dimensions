import Proofs.Upper.Reversible.Schedule
import Proofs.Upper.Joint.Local

/-! A single private natural q controls the lower and upper
multiplicity of every cycle. It need not be near the designation
in a replacement solution. -/

namespace VASS.Ordinary.Raw.Interior

open Chain Reversible Rounding Linear

variable {d k b m q D M L N B R H U Z : ℕ} {J : Journey d} {G : List (Arc d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {p : Raw.Price d} {P : Sheet d} {x y : Stocking d}

def low (k : ℕ) := 2*(1+k)
def minimum (b : ℕ) := 2*endFactor b + 1

def Ratios (k b U q : ℕ) (n : I → ℕ) :=
  minimum b ≤ q ∧ (∀ i, q*low k ≤ n i) ∧ ∀ i, n i ≤ q*U

omit [Fintype I] in
theorem Ratios.pos (h : Ratios k b U q n) : 0 < q :=
  (Nat.succ_pos _).trans_le h.1

theorem Ratios.enough (h : Ratios k b U q n) (hs : single C ≤ k)
    (hb : U*k ≤ b) : Enough C n k b q := by
  constructor
  · intro i
    have he : rounds b q ≤ q*2 := by
      have := h.1
      unfold minimum at this
      unfold rounds
      omega
    apply le_trans (Nat.mul_le_mul_right _ he)
    rw [mul_assoc]
    exact h.2.1 i
  · apply le_trans _ (Nat.mul_le_mul (Nat.le_add_left q (2*endFactor b)) hb)
    rw [← mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ hs)
    rw [single,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h.2.2 i)

abbrev Vars (P : Sheet d) := Local.Vars P ⊕ Unit
abbrev Rows (P : Sheet d) := Unit ⊕ Fin P.count ⊕ Fin P.count

def slot (P : Sheet d) (i : Fin P.count) : Local.Vars P := .inr (.inr i)

def matrix (P : Sheet d) (k U : ℕ) : Rows P → Vars P → ℤ
  | .inl _ => Sum.elim 0 (fun _ => 1)
  | .inr (.inl i) => Sum.elim (one (slot P i)) (fun _ => -(low k : ℤ))
  | .inr (.inr i) => Sum.elim (-one (slot P i)) (fun _ => (U : ℤ))

def rhs (P : Sheet d) (b : ℕ) : Rows P → ℤ
  | .inl _ => minimum b
  | .inr _ => 0

theorem read_aux (a : ℤ) (v : Unit → ℕ) :
    Linear.read (fun _ => a) v = a*v () := by simp [Linear.read]

theorem read_min (v : Vars P → ℕ) :
    Linear.read (matrix P k U (.inl ())) v = v (.inr ()) := by
  rw [matrix,read_pair,read_nil,read_aux,one_mul,zero_add]
  rfl

theorem read_low (v : Vars P → ℕ) (i : Fin P.count) :
    Linear.read (matrix P k U (.inr (.inl i))) v =
      Local.counts (v ∘ Sum.inl) i - (v (.inr ()) : ℤ)*low k := by
  rw [matrix,read_pair,read_aux,read_one,neg_mul,mul_comm,sub_eq_add_neg]
  rfl

theorem read_high (v : Vars P → ℕ) (i : Fin P.count) :
    Linear.read (matrix P k U (.inr (.inr i))) v =
      (v (.inr ()) : ℤ)*U - Local.counts (v ∘ Sum.inl) i := by
  rw [matrix,read_pair,read_aux,read_neg,read_one,mul_comm,sub_eq_add_neg,add_comm]
  rfl

end VASS.Ordinary.Raw.Interior
