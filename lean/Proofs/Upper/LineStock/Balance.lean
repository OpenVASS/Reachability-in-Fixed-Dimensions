import Statements.LineStock
import Proofs.Upper.ProjectedStack.Stock
import Proofs.Upper.Conic.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

namespace Matching

variable {i j : Fin n} {z u v : ℝ × (Fin n → ℝ)} {S T : Finset (Fin n)}

def amount (f : Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) (k : ℕ) :=
  z.1 + ∑ i, if i.val < k then z.2 i * f i else 0

structure Solvent (f : Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) : Prop where
  cash : 0 ≤ z.1
  weights : ∀ i, 0 ≤ z.2 i
  floor : ∀ k, 0 ≤ amount f z k

def Pair (f : Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) := Solvent f z ∧ Times 2 z.2

def spot (i : Fin n) (x : ℝ) (j : Fin n) : ℝ := if j = i then x else 0

theorem spot_value (f : Fin n → ℝ) (x : ℝ) (i : Fin n) (k : ℕ) :
    (∑ j, if j.val < k then spot i x j * f j else 0) = if i.val < k then x*f i else 0 := by
  rw [sum_eq_single i]
  · simp [spot]
  · intro j _ hj
    simp [spot,hj]
  · simp

theorem single (f : Fin n → ℝ) (y x : ℝ) (i : Fin n) (k : ℕ) :
    amount f (y,spot i x) k = y + if i.val < k then x*f i else 0 := by
  simp only [amount,spot_value]

theorem double (f : Fin n → ℝ) (x y : ℝ) (i j : Fin n) (k : ℕ) :
    amount f (0,spot i x + spot j y) k =
      (if i.val < k then x*f i else 0) + (if j.val < k then y*f j else 0) := by
  simp only [amount,Pi.add_apply,add_mul,ite_add_zero,Finset.sum_add_distrib,spot_value,zero_add]

theorem amount_sub (f : Fin n → ℝ) (u v : ℝ × (Fin n → ℝ)) (k : ℕ) :
    amount f (u-v) k = amount f u k - amount f v k := by
  have ite_sub_zero (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x-y else 0) = (if p then x else 0) - (if p then y else 0) := by
    split <;> simp
  simp only [amount,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub_mul,ite_sub_zero,
    Finset.sum_sub_distrib]
  ring

theorem subtract (hc : u.1 ≤ z.1) (hw : ∀ i, u.2 i ≤ z.2 i)
    (hf : ∀ k, amount f u k ≤ amount f z k) : Solvent f (z-u) :=
  ⟨sub_nonneg.mpr hc,fun i => sub_nonneg.mpr (hw i),fun k => by
    rw [amount_sub];exact sub_nonneg.mpr (hf k)⟩

theorem one_time (i : Fin n) (x : ℝ) : Times 2 (spot i x) :=
  ⟨{i},by simp,fun _ hi => if_neg (by simpa using hi)⟩

theorem two_times (i j : Fin n) (x y : ℝ) : Times 2 (spot i x + spot j y) := by
  refine ⟨{i,j},card_insert_le _ _ |>.trans (by simp),?_⟩
  intro k hk
  simp at hk
  simp [spot,hk]

end Matching
end VASS.Ordinary.Raw.Terminal
