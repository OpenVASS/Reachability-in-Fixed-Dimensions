import Statements.PositionFlow
import Proofs.Upper.PositionTotals.Theorem

/-! At a given stock coordinate and date only the assigned return
and position contribute. This also proves zero demand off the free set. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {F : Shorten.Slot d I} {v : List (Arc d)} {g : Arc d → ℤ}
    {x : Row d}

noncomputable def stock (l : Lot d (K × Fin d) I) (ai : K × Fin d) :=
  readings l.map l.query.word (.inl ai)

theorem native_stock (F : Shorten.Slot d I) (X : Place d) (a a' : K)
    (t : ℕ) (e : Pattern d) (i : Fin d) :
    stock (native F X a' t e) (a,i) =
      if a = a' ∧ i ∈ X.free then
        (effect (e.word F.graph (F.guard \ X.free)) i : ℝ) else 0 := by
  simp only [stock,native,makeLot,readings,nativeMap]
  split <;> simp

theorem column_stock (K : Type) (d : ℕ) (c : I → ℤ) (ai : K × Fin d) :
    stock (columnLot K d c) ai = 0 := by simp [stock,columnLot,makeLot,readings]

variable [Fintype K]

theorem stock_sum (ht : t < h) (D : K → Shorten.Slot d I) (Y : K → ℕ → Place d)
    (b : List (I → ℤ)) (a : K) (i : Fin d) (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ u, if (items h D Y b u).time = t then g (stock (lots h D Y b u) (a,i)) else 0) =
    if i ∈ (Y a t).free then
      ∑ u, g (effect (((Y a t).items.get u).word (D a).graph
        ((D a).guard \ (Y a t).free)) i)
    else 0 := by
  rw [index_sum]
  have hz : (∑ v, if (items h D Y b (.inr v)).time = t then
      g (stock (lots h D Y b (.inr v)) (a,i)) else 0) = 0 := by
    simp only [lots,column_stock,hg,ite_self,sum_const_zero]
  rw [hz,add_zero,sum_eq_single_of_mem a (mem_univ _)]
  · rw [sum_eq_single_of_mem (⟨t,ht⟩ : Fin h) (mem_univ _)]
    · by_cases hi : i ∈ (Y a t).free <;>
        simp [items,lots,native_stock,hi,hg,show ∀ X e, (native (D a) X a t e).item.time = t
          from fun _ _ => rfl]
    intro s _ hs
    have he : s.val ≠ t := fun e => hs (Fin.ext e)
    apply sum_eq_zero
    intro u _
    exact if_neg he
  intro a' _ ha
  simp only [lots,native_stock,Ne.symm ha,false_and,if_false,hg,ite_self,sum_const_zero]

end VASS.Ordinary.Travel.Pricing.Tiles
