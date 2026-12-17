import Proofs.Upper.ExtraSupply.Labels

/-! Count bounded integral columns and discard all copies of the rare
ones. The threshold can cover more than one deletion per option. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {I J U K : Type} {d k h t p q r L M R B H m n P N D : ℕ}
    {A : I → U → ℤ} {w y z : List U} {c : I → ℤ} {i : I} {b f : List (I → ℤ)}

variable [Fintype I]

theorem column_count (s : Multiset (I → ℤ)) (hs : ∀ c ∈ s, ∀ i, (c i).natAbs ≤ L) :
    s.toFinset.card ≤ columns (Fintype.card I) L := by
  let code : s.toFinset → I → Fin (2*L+1) :=
    fun c i => ⟨(c.val i + L).toNat,by
      have := hs _ (Multiset.mem_toFinset.mp c.property) i
      omega⟩
  have hc : Function.Injective code := by
    intro a b he
    apply Subtype.ext
    funext i
    have ha := hs _ (Multiset.mem_toFinset.mp a.property) i
    have hb := hs _ (Multiset.mem_toFinset.mp b.property) i
    have he' : (a.val i + L).toNat = (b.val i + L).toNat :=
      congrArg Fin.val (congrFun he i)
    omega
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,columns] using Fintype.card_le_of_injective code hc

theorem extras (ha : ∀ i u, u ∈ w → (A i u).natAbs ≤ L) (N : ℕ) :
    ∃ b, Extras A w L N b := by
  let s := (w : Multiset U).map (col A)
  let b := (frequent s N).toList
  let f := (rare s N).toList
  have hs : ∀ c ∈ s, ∀ i, (c i).natAbs ≤ L := by
    intro c hc i
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hc
    exact ha i u (Multiset.mem_coe.mp hu)
  have hp : (b ++ f).Perm (w.map (col A)) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add,← Multiset.map_coe]
    simpa only [b,f,Multiset.coe_toList] using frequent_add s N
  have hl := hp.length_eq
  rw [List.length_append,List.length_map] at hl
  have he : w.length - b.length = f.length := by omega
  refine ⟨b,?_,by omega,?_,?_,?_⟩
  · intro c hc
    exact hs c (Multiset.mem_of_le (frequent_le s N) (Multiset.mem_toList.mp hc))
  · rw [he,show f.length = (rare s N).card by simp [f]]
    exact (rare_bound s N).trans (Nat.mul_le_mul_right _ (column_count s hs))
  · intro i
    rw [total_perm hp i,add_sub_cancel_left,he]
    exact total_error (fun _ h => hs _ (Multiset.mem_filter.mp (Multiset.mem_toList.mp h)).1) i
  intro g hg hg'
  apply to_labels
  refine le_trans ?_ (frequent_le s N)
  exact enough (fun _ h => frequent_count h)
    (fun _ h => Multiset.mem_toList.mp (hg' (Multiset.mem_coe.mp h))) (by simpa using hg)

theorem extra_supply : ExtraSupply := by
  intro I U _ A w L N ha
  exact extras ha N

end VASS.Ordinary.Travel.Pricing.Tiles
