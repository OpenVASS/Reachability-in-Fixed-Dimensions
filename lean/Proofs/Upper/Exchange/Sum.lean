import Proofs.Upper.Exchange.Score
import Statements.Profiles
import Mathlib.Algebra.BigOperators.Pi

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}
variable {I : Type} {s t : Finset I} {P Q : Packet} {A B : I → Packet}

@[simp] theorem score_null (g : ℕ → ℤ) (k : ℕ) :
    score g 0 k = 0 := by simp [score]

theorem score_add (g : ℕ → ℤ) (f f' : ℕ → ℕ) (k : ℕ) :
    score g (f+f') k = score g f k + score g f' k := by
  simp [score,add_mul,sum_add_distrib]

theorem score_scale (g : ℕ → ℤ) (m : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    score g (m • f) k = (m : ℤ)*score g f k := by
  simp [score,mul_sum,mul_assoc]

theorem score_sum (g : ℕ → ℤ) (s : Finset I) (f : I → ℕ → ℕ) (k : ℕ) :
    score g (∑ i ∈ s, f i) k = ∑ i ∈ s, score g (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,score_add,ih,sum_insert hi]

theorem load_sum (s : Finset I) (A : I → Packet) :
    load (∑ i ∈ s, A i) = ∑ i ∈ s, load (A i) := by
  simp only [load,Prod.fst_sum,Prod.snd_sum,sum_add_distrib]

theorem sum_gain (g : ℕ → ℤ) (k : ℕ) (s : Finset I) (A : I → Packet) :
    score g (∑ i ∈ s, A i).2.2 k = ∑ i ∈ s, score g (A i).2.2 k := by
  rw [Prod.snd_sum,Prod.snd_sum,score_sum]

theorem Inside.sum (h : ∀ i ∈ s, Inside n d (A i)) : Inside n d (∑ i ∈ s, A i) := by
  intro k hk
  rw [sum_gain,Prod.fst_sum,Prod.snd_sum,Prod.fst_sum,Nat.cast_sum,Nat.cast_sum,
    ← sum_neg_distrib]
  exact ⟨sum_le_sum (fun i hi => (h i hi _ hk).1),sum_le_sum (fun i hi => (h i hi _ hk).2)⟩

theorem Limited.sum (h : ∀ i ∈ s, Limited n 1 (A i)) (hs : s.card ≤ N) :
    Limited n N (∑ i ∈ s, A i) := by
  constructor
  · rw [load_sum]
    exact (sum_le_sum (fun i hi => (h i hi).1)).trans (by simpa using hs)
  · intro j hj
    rw [Prod.snd_sum,Prod.snd_sum,sum_apply]
    exact (sum_le_sum (fun i hi => (h i hi).2 j hj)).trans (by simpa using hs)

theorem Coincide.sum (h : ∀ i ∈ s, Coincide n d (A i) (B i)) :
    Coincide n d (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  simp only [Coincide,Prod.fst_sum,Prod.snd_sum,score_sum]
  exact ⟨sum_congr rfl (fun i hi => (h i hi).1),
    sum_congr rfl (fun i hi => (h i hi).2.1),sum_congr rfl (fun i hi => (h i hi).2.2)⟩

end VASS.Ordinary.Raw.Reward.Layers
