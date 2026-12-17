import Statements.TileSupply
import Proofs.Upper.TilePacking.Theorem

/-! Encode a pattern by one bounded configuration and a count per
arc in the graph. Neither controls nor arc names need to be small. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop} {X : Finset (Config d)}
    {P N D : ℕ}

theorem Pattern.Valid.starts (h : e.Valid G S m b) : e.base ∈ Tiles.starts G m := by
  obtain ⟨hc,_,w,hn,_,hr⟩ := h
  cases w with
  | nil => contradiction
  | cons a w =>
    obtain ⟨he,ha,_⟩ := Walk.cons_iff.mp hr.trace
    exact start_member (List.mem_map.mpr ⟨a,ha,he.symm⟩) hc

theorem Pattern.Valid.subset (h : e.Valid G S m b) (ha : a ∈ e.letters) : a ∈ G := by
  obtain ⟨_,_,w,_,he,hr⟩ := h
  rw [← he] at ha
  exact hr.trace.subset (Multiset.mem_coe.mp ha)

theorem Pattern.Valid.count (h : e.Valid G S m b) (a : Arc d) :
    e.letters.count a ≤ b := (Multiset.count_le_card ..).trans h.2.1

theorem bases_le (m : ℕ) (hl : G.length ≤ L) :
    bases d G.length m ≤ bases d L m := Nat.mul_le_mul_right _ hl

theorem count_patterns (hl : G.length ≤ L) (hs : ∀ e ∈ s, e.Valid G S m b) :
    s.toFinset.card ≤ types d L m b := by
  let A := s.toFinset
  have h (i : A) := hs i.val (Multiset.mem_toFinset.mp i.property)
  let key : A → (starts G m) × (G.toFinset → Fin (b+1)) := fun i =>
    (⟨i.val.base,(h i).starts⟩,fun a => ⟨i.val.letters.count a.val,
      Nat.lt_succ_of_le ((h i).count a.val)⟩)
  have hk : Function.Injective key := by
    intro i j he
    have h₁ : i.val.base = j.val.base := congrArg (fun c => c.1.val) he
    have h₂ : i.val.letters = j.val.letters := by
      refine Multiset.ext.mpr fun a => ?_
      by_cases ha : a ∈ G
      · exact congrArg (fun c => (c.2 ⟨a,List.mem_toFinset.mpr ha⟩).val) he
      rw [Multiset.count_eq_zero_of_notMem (fun h' => ha ((h i).subset h')),
        Multiset.count_eq_zero_of_notMem (fun h' => ha ((h j).subset h'))]
    apply Subtype.ext
    have ext (e e' : Pattern d) (hb : e.base = e'.base) (hl : e.letters = e'.letters) :
        e = e' := by cases e; cases e'; congr
    exact ext _ _ h₁ h₂
  have hx := Fintype.card_le_of_injective key hk
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hx
  exact hx.trans (Nat.mul_le_mul ((card_starts G m).trans (bases_le _ hl))
    (Nat.pow_le_pow_right (by omega : 0 < b+1) (G.toFinset_card_le.trans hl)))

end VASS.Ordinary.Travel.Pricing.Tiles
