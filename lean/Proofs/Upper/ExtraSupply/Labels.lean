import Statements.ExtraSupply
import Proofs.Upper.PositionCharge.Theorem

/-! Lift a subinventory along an arbitrary map. A bounded request
may contain repeated copies of a single observation column. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {I J U K : Type} {d k h t p q r L M R B H m n P N D : ℕ}
    {A : I → U → ℤ} {w y z : List U} {c : I → ℤ} {i : I} {b f : List (I → ℤ)}

theorem lift_map {α β : Type} {s : Multiset α} {u v : Multiset β} (g : α → β)
    (h : s.map g = u + v) :
    ∃ y z : Multiset α, y + z = s ∧ z.map g = u := by
  induction u using Multiset.induction_on generalizing s with
  | empty => exact ⟨s,0,add_zero _,Multiset.map_zero _⟩
  | cons a u ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨x,hx,he,h'⟩ := (Multiset.map_eq_cons _ _ _ _).mpr h
    obtain ⟨y,z,hy,hz⟩ := ih h'
    exact ⟨y,x ::ₘ z,by rw [Multiset.add_cons,hy,Multiset.cons_erase hx],
      by rw [Multiset.map_cons,hz,he]⟩

theorem to_labels (hf : (f : Multiset (I → ℤ)) ≤ (w : Multiset U).map (col A)) :
    ∃ y z : List U, (y ++ z).Perm w ∧ z.length = f.length ∧
      ∀ i, (z.map (A i)).sum = total f i := by
  obtain ⟨v,h⟩ := Multiset.le_iff_exists_add.mp hf
  obtain ⟨y,z,hy,hz⟩ := lift_map _ h
  have hp : (z.toList.map (col A)).Perm f := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe,Multiset.coe_toList,hz]
  refine ⟨y.toList,z.toList,Multiset.coe_eq_coe.mp ?_,?_,fun i => ?_⟩
  · rw [← Multiset.coe_add]
    simpa using hy
  · simpa using hp.length_eq
  simpa [total,List.map_map,Function.comp_def,col] using (hp.map fun c => c i).sum_eq

theorem total_error (hb : ∀ c ∈ b, ∀ i, (c i).natAbs ≤ L) (i : I) :
    (total b i).natAbs ≤ L * b.length := by
  induction b with
  | nil => simp [total]
  | cons c b ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    change (c i + total b i).natAbs ≤ _
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hb c (by simp) i)
      (ih fun _ h => hb _ (List.mem_cons_of_mem _ h)))

theorem total_perm (h : (b ++ f).Perm (w.map (col A))) (i : I) :
    (w.map (A i)).sum = total b i + total f i := by
  simpa [total,List.map_map,Function.comp_def,col] using (h.symm.map fun c => c i).sum_eq

end VASS.Ordinary.Travel.Pricing.Tiles
