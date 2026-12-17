import Proofs.Upper.EditRequests.Rows

/-! A suffix sum for each prefix inequality produces an increasing
cut price. The only changes occur at nonfree sites. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U V : Type} {i : I} {j : J} {u : U} {h t r n L M : ℕ}
    {T : ℕ → Finset I} {s : Finset ℕ} {w : List U} {f : U → Move I J}

namespace Test

variable {y : Index I J n → ℝ}

noncomputable def tail (T : ℕ → Finset I) (s : Finset ℕ) (h : ℕ)
    (y : Index I J n → ℝ) (t : ℕ) (i : I) :=
  ∑ k : Fin (n+1), if t < position T s h i k + 1 then y (.inr (.inr (i,k))) else 0

theorem decreasing (T : ℕ → Finset I) (s : Finset ℕ) (h : ℕ) (hy : 0 ≤ y) :
    Antitone (tail T s h y) := by
  intro t r htr i
  refine sum_le_sum fun k _ => ?_
  split_ifs <;> first | exact le_rfl | exact hy _ | omega

theorem constant (s : Finset ℕ) (y : Index I J n → ℝ) (ht : t < h) (hi : i ∈ T t) :
    tail T s h y t i = tail T s h y (t+1) i := by
  refine sum_congr rfl fun k _ => ?_
  have := not_free (s := s) (k := k.val) ht hi
  split_ifs <;> first | rfl | omega

def finalPrice (y : Index I J n → ℝ) (a : I ⊕ J) :=
  y (.inl a) - y (.inr (.inl a))

noncomputable def price (T : ℕ → Finset I) (s : Finset ℕ) (h : ℕ)
    (y : Index I J n → ℝ) (t : ℕ) (i : I) := finalPrice y (.inl i) - tail T s h y t i

variable [Fintype I] [Fintype J]

theorem value (f : U → Move I J) (T : ℕ → Finset I) (s : Finset ℕ) (h : ℕ)
    (y : Index I J n → ℝ) (u : U) :
    price T s h y (f u).time ⬝ᵥ (fun i => ((f u).stock i : ℝ)) +
      (fun j => finalPrice y (.inr j)) ⬝ᵥ (fun j => ((f u).obs j : ℝ)) =
      ∑ j, y j * rows f T s h n j u := by
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,price,dotProduct,finalPrice,
    tail,rows,full,Int.cast_neg,Int.cast_ite,Int.cast_zero,sub_mul,sum_mul,
    mul_neg,sum_neg_distrib,sum_sub_distrib,mul_ite,ite_mul,mul_zero,zero_mul]
  ring

theorem opposed (hy : 0 ≤ y)
    (he : ∀ u, (∑ j, y j * rows f T s h n j u) ≤ -(M:ℝ)) :
    Opposed T f h M := by
  refine ⟨price T s h y,fun j => finalPrice y (.inr j),?_,?_,?_⟩
  · intro t r htr i
    exact sub_le_sub le_rfl (decreasing T s h hy htr i)
  · intro t ht i hi
    simp only [price,constant s y ht hi]
  exact fun u => (value f T s h y u).le.trans (he u)

end Test

end VASS.Linear.Edit
