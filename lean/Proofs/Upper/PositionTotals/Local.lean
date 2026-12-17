import Statements.PositionTotals
import Proofs.Upper.PositionLots.Theorem

/-! Recover the inventory under the sum over occurrences. The
representatives need not be the individual words that were packed. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {F : Shorten.Slot d I} {v : List (Arc d)} {g : Arc d → ℤ}

theorem get_sum {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (∑ u, f (l.get u)) = (l.map f).sum := by
  have he := congrArg List.sum (List.map_ofFn l.get f)
  rw [List.ofFn_get,List.sum_ofFn] at he
  exact he.symm

theorem index_sum {α : Type} [AddCommMonoid α] [Fintype K]
    (f : Index h Y b → α) :
    (∑ u, f u) = (∑ a : K, ∑ t : Fin h, ∑ u : Fin (Y a t).items.length,
      f (.inl ⟨a,t,u⟩)) + ∑ v, f (.inr v) := by
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_sigma]

theorem Place.representatives (hx : ∀ e ∈ X.pool, e.Valid G S m B) :
    (X.items.flatMap (Pattern.word G S)).Perm X.kept := by
  apply Multiset.coe_eq_coe.mp
  rw [← Multiset.coe_bind,items,kept,Multiset.coe_toList,Multiset.coe_toList]
  exact Multiset.bind_congr fun e he => (hx e he).word.2.1

theorem Place.length_sum (hx : ∀ e ∈ X.pool, e.Valid G S m B) :
    (∑ u, ((X.items.get u).word G S).length) = covered X.pool := by
  have h := (Place.representatives hx).length_eq
  rw [List.flatMap_def,List.length_flatten,List.map_map,Place.kept_length] at h
  exact (get_sum X.items fun e => (e.word G S).length).trans h

theorem Place.reading_sum (hx : ∀ e ∈ X.pool, e.Valid G S m B) (g : Arc d → ℤ) :
    (∑ u, reading g ((X.items.get u).word G S)) = reading g X.kept := by
  have h := reading_perm g (Place.representatives hx)
  rw [List.flatMap_def,reading_flatten,List.map_map] at h
  exact (get_sum X.items fun e => reading g (e.word G S)).trans h

theorem native_length (hx : ∀ e ∈ X.pool, e.Valid F.graph (F.guard \ X.free) m B)
    (a : K) (t : ℕ) : (∑ u, (native F X a t (X.items.get u)).item.length) =
      (covered X.pool : ℝ) := by
  simpa only [native,makeLot,Nat.cast_sum] using
    congrArg (Nat.cast : ℕ → ℝ) (Place.length_sum hx)

theorem native_obs (hx : ∀ e ∈ X.pool, e.Valid F.graph (F.guard \ X.free) m B)
    (a : K) (t : ℕ) (j : I) : (∑ u, (native F X a t (X.items.get u)).item.obs j) =
      (reading (F.row j) X.kept : ℝ) := by
  simpa only [native,makeLot,readings,nativeMap,Int.cast_sum] using
    congrArg (Int.cast : ℤ → ℝ) (Place.reading_sum hx (F.row j))

end VASS.Ordinary.Travel.Pricing.Tiles
