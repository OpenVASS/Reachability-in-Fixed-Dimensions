import Statements.Hardness
import Proofs.Complexity.Bounds
import Proofs.Printing

namespace VASS.Numerical

open Function

theorem sum_le {n b : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i ≤ b) : sum f n ≤ n*b := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self _))

theorem sum_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,ih (fun i hi => h i (by omega)),h n (by omega)]

/-- A fixed-degree polynomial in the answer covers every call,
including the recursive calls in the implementation of the padding. -/
theorem expansion_le (k x : ℕ) : expansion k x ≤ (F k x + 2)^(2*k+1) := by
  induction k generalizing x with
  | zero => simp [expansion,F]
  | succ k ih =>
    let y := F (k+1) x + 2
    have hy : x+2 ≤ y := Nat.add_le_add_right (le_F _ _) _
    have hp : 1 ≤ y := by omega
    have hv : y ≤ y^(2*k+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp (by omega : 1 ≤ 2*k+1)
    have h : ∀ i < x+1, expansion k ((F k)^[i] x) ≤ y^(2*k+1) := by
      intro i hi
      have he : F k ((F k)^[i] x) ≤ F (k+1) x := by
        rw [← iterate_succ_apply' (F k) i x]
        exact iterate_nat_le (le_F k) hi x
      exact (ih _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right he _) _)
    rw [expansion]
    change (x+2)*y + sum _ (x+1) ≤ y^(2*(k+1)+1)
    calc
      _ ≤ y*y^(2*k+1) + y*y^(2*k+1) :=
        Nat.add_le_add (Nat.mul_le_mul hy hv)
          ((sum_le h).trans (Nat.mul_le_mul_right _ (by omega)))
      _ = 2*y^(2*k+1+1) := by rw [pow_succ' y (2*k+1),two_mul (y*y^(2*k+1))]
      _ ≤ y*y^(2*k+1+1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [← pow_succ',show 2*k+1+1+1=2*(k+1)+1 by omega]

def Computes (k : ℕ) {X : Type} (V : (X → ℕ) → Prop) (f : X → ℕ) : Prop :=
  ∃ t, Eval k V f t

namespace Computes

variable {X Y : Type} {k : ℕ} {V : (X → ℕ) → Prop} {W : (Y → ℕ) → Prop} {f g : X → ℕ}

theorem var (h : V f) : Computes k V f := ⟨_,.var h⟩
theorem const (n : ℕ) : Computes k V (fun _ => n) := ⟨_,.const n⟩

theorem op (o : Op) (h : Computes k V f) (g' : Computes k V g) :
    Computes k V (fun x => o.apply (f x) (g x)) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g'
  exact ⟨_,.op o a b⟩

theorem add (h : Computes k V f) (h' : Computes k V g) :
    Computes k V (fun x => f x + g x) := h.op .add h'
theorem sub (h : Computes k V f) (h' : Computes k V g) :
    Computes k V (fun x => f x - g x) := h.op .sub h'
theorem mul (h : Computes k V f) (h' : Computes k V g) :
    Computes k V (fun x => f x * g x) := h.op .mul h'
theorem pow (h : Computes k V f) (h' : Computes k V g) :
    Computes k V (fun x => f x ^ g x) := h.op .pow h'

theorem pred (h : Computes k V f) : Computes k V (fun x => F (k-1) (f x)) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,.pred h⟩

theorem total {p : X × ℕ → ℕ} (h : Computes k V f) (b : Computes k (index V) p) :
    Computes k V (fun x => sum (fun i => p (x,i)) (f x)) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,b⟩ := b
  exact ⟨_,.total h b⟩

theorem idx : Computes k (index V) Prod.snd := var (.inl rfl)

theorem lift {u : Y → X} (h : Computes k V f)
    (e : ∀ f, V f → W (f ∘ u)) : Computes k W (f ∘ u) := by
  obtain ⟨_,h⟩ := h
  induction h generalizing Y with
  | var h => exact var (e _ h)
  | const n => exact const n
  | op o _ _ ih ig => exact op o (ih e) (ig e)
  | pred _ ih => exact pred (ih e)
  | @total Z U n a p b _ _ ih ig =>
    have he : ∀ f, index U f → index W (f ∘ (fun y : Y × ℕ => (u y.1,y.2))) := by
      rintro f (rfl | ⟨g,hg,rfl⟩)
      · exact .inl rfl
      · exact .inr ⟨_,e _ hg,rfl⟩
    exact (ih e).total (ig he)

theorem fst (h : Computes k V f) : Computes k (index V) (f ∘ Prod.fst) :=
  h.lift (fun g hg => .inr ⟨g,hg,rfl⟩)

theorem subst {u : Y → X} (h : Computes k V f)
    (e : ∀ f, V f → Computes k W (f ∘ u)) : Computes k W (f ∘ u) := by
  obtain ⟨_,h⟩ := h
  induction h generalizing Y with
  | var h => exact e _ h
  | const n => exact const n
  | op o _ _ ih ig => exact op o (ih e) (ig e)
  | pred _ ih => exact pred (ih e)
  | @total Z U n a p b _ _ ih ig =>
    have he : ∀ f, index U f → Computes k (index W) (f ∘ (fun y : Y × ℕ => (u y.1,y.2))) := by
      rintro f (rfl | ⟨g,hg,rfl⟩)
      · exact idx
      · exact (e _ hg).fst
    exact (ih e).total (ig he)

theorem arithmetic {u : Y → X} (h : Arithmetic V f) (e : ∀ g, V g → Computes k W (g ∘ u)) :
    Computes k W (f ∘ u) := by
  induction h with
  | var h => exact e _ h
  | const n => exact const _
  | add _ _ h g => exact h.add g
  | sub _ _ h g => exact h.sub g
  | mul _ _ h g => exact h.mul g
  | pow _ _ h g => exact h.pow g

end Computes

def wordVars (g : Word → ℕ) := g = encode ∨ g = List.length

theorem input_ok (k : ℕ) (g : Word → ℕ) (h : inputs k g) : Computes k wordVars g := by
  rcases h with rfl | rfl | ⟨c,rfl⟩
  · exact .var (.inl rfl)
  · exact .var (.inr rfl)
  · have hb : ∀ j, Computes k wordVars (fun w => (F (k-1))^[j] (w.length+c)) := by
      intro j
      induction j with
      | zero => exact (Computes.var (show wordVars List.length from .inr rfl)).add (.const _)
      | succ j ih => rw [iterate_succ'];exact ih.pred
    exact hb c

end VASS.Numerical
