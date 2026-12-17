import Proofs.Transducer.Operations

namespace VASS.Printer

open Function Numerical Bounds

/-- All calls of the fast-growing function are expanded into finite
code. A spare counter receives the initial argument plus one. -/
def hierarchy : ℕ → Code
  | 0 => .inc
  | k+1 => .fresh (plus ;;ₚ .inc ;;ₚ .loop (.under (hierarchy k)))

def budget : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, y => 5*y+2+(1+((y+1)*(1+budget k y)+1))

theorem hierarchy_run (k n y : ℕ) (x : Stack) (h : F k n ≤ y) :
    Pure (hierarchy k) (budget k y) (n::x) (F k n::x) := by
  induction k generalizing n with
  | zero => exact .inc
  | succ k ih =>
    have hn := (le_F _ _).trans h
    have he := repeat_run (n := n+1) (t := budget k y) (p := hierarchy k)
      (fun i => ((F k)^[i] n)::x) (by
        intro i hi
        simp only [iterate_succ_apply']
        exact ih _ (by
          rw [← iterate_succ_apply' (F k) i n]
          exact (iterate_nat_le (le_F k) hi n).trans h))
    have ha := plus_run 0 n x
    rw [Nat.zero_add] at ha
    have hh := (ha.seq (Pure.inc.seq he)).fresh
    apply hh.more
    rw [budget]
    have hm := Nat.mul_le_mul_right (1+budget k y) (show n+1 ≤ y+1 by omega)
    omega

theorem budget_small {Y : Type} {S : Family Y} {g : Y → ℕ} (j : ℕ) (h : Within S g) :
    Within S (fun y => budget j (g y)) := by
  induction j with
  | zero => exact .const 1
  | succ j ih =>
    exact (((Within.const 5).mul h).add (.const 2)).add
      ((Within.const 1).add (((h.add (.const 1)).mul ((Within.const 1).add ih)).add (.const 1)))

/-- On entry to a summand the first live counter is the index, followed
by the partial sum. The summand sees the index and the original inputs. -/
def sumBody (p : Code) : Code := .swap (.fresh (bypass p ;;ₚ pour)) ;;ₚ .inc

def sumCode (p : Code) : Code :=
  .fresh (.swap (.fresh (.swap (.loop (.under (sumBody p))) ;;ₚ clear)) ;;ₚ pour)

def sumCost (n y t : ℕ) := n*(1+(t+(y*2+1)+1))+1+(n*2+1)+(y*2+1)

theorem sum_body {p : Code} {i a b t : ℕ} {x : Stack}
    (h : Pure p t (0::i::x) (b::i::x)) :
    Pure (sumBody p) (t+(b*2+1)+1) (i::a::x) ((i+1)::(a+b)::x) :=
  ((h.bypass.seq (pour_run b a _)).fresh.swap).seq .inc

theorem sum_mono (f : ℕ → ℕ) : Monotone (sum f) := by
  intro i j h
  induction h with
  | refl => exact le_rfl
  | step e ih => exact ih.trans (Nat.le_add_right ..)

theorem sum_run {p : Code} (n t : ℕ) (f : ℕ → ℕ) (x : Stack)
    (h : ∀ i < n, Pure p t (0::i::x) (f i::i::x)) :
    Pure (sumCode p) (sumCost n (sum f n) t) (n::x) (sum f n::x) := by
  have he := repeat_run (n := n) (p := sumBody p) (t := t+(sum f n*2+1)+1)
    (fun i => i::sum f i::x) (by
      intro i hi
      simp only [sum]
      apply (sum_body (a := sum f i) (h i hi)).more
      have ht := sum_mono f hi
      rw [sum] at ht
      omega)
  have hf := pour_run (sum f n) 0 x
  rw [Nat.zero_add] at hf
  exact (((he.swap.seq (clear_run n _)).fresh.swap).seq hf).fresh

theorem sum_cost_small {Y : Type} {S : Family Y} {n y t : Y → ℕ}
    (hn : Within S n) (hy : Within S y) (ht : Within S t) :
    Within S (fun i => sumCost (n i) (y i) (t i)) :=
  let e := (hy.mul (.const 2)).add (.const 1)
  (((hn.mul ((Within.const 1).add ((ht.add e).add (.const 1)))).add (.const 1)).add
    ((hn.mul (.const 2)).add (.const 1))).add e

end VASS.Printer
