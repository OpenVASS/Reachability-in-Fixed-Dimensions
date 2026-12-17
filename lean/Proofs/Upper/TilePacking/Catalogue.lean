import Proofs.Upper.TilePacking.Cuts

/-! Possible low configurations at initial cuts. Controls need no
numerical bound, since only sources of actual arcs are used. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop} {X : Finset (Config d)}

def starts (G : List (Arc d)) (m : ℕ) : Finset (Config d) :=
  ((G.map Arc.src).toFinset ×ˢ (univ : Finset (Fin d → Fin (m+1)))).image
    fun y => ⟨y.1,fun i => (y.2 i).val⟩

theorem card_starts (G : List (Arc d)) (m : ℕ) : (starts G m).card ≤ bases d G.length m := by
  unfold starts
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (List.length_map ..).le)

theorem start_member {c : Config d} (hp : c.pc ∈ G.map Arc.src) (hc : ∀ i, c.stock i ≤ m) :
    c ∈ starts G m := by
  let t : Fin d → Fin (m+1) := fun i => ⟨c.stock i,Nat.lt_succ_of_le (hc i)⟩
  exact mem_image.mpr ⟨(c.pc,t),mem_product.mpr ⟨List.mem_toFinset.mpr hp,mem_univ _⟩,rfl⟩

def Listed (X : Finset (Config d)) (S : Finset (Fin d)) (m : ℕ)
    (x : Row d) (w : List (Arc d)) :=
  ∀ u a v, w = u ++ a::v → small S m (x + effect u) → project S a.src (x + effect u) ∈ X

theorem list_starts (S : Finset (Fin d)) (m : ℕ) (x : Row d) (hw : Walk G p w q) :
    Listed (starts G m) S m x w := by
  rintro u a v rfl hs
  have ha : a ∈ G := hw.subset (List.mem_append_right _ List.mem_cons_self)
  exact start_member (List.mem_map.mpr ⟨a,ha,rfl⟩) (small_project hs _)

theorem Listed.first (h : Listed X S m x (a::v)) (hx : small S m x) :
    project S a.src x ∈ X := by
  simpa [zero_effect] using h [] a v rfl (by simpa [zero_effect] using hx)

theorem Listed.suffix (h : Listed X S m x (u ++ w)) :
    Listed X S m (x + effect u) w := by
  rintro v a z rfl hs
  rw [add_assoc,← pair_effect] at hs ⊢
  exact h _ _ _ (List.append_assoc ..).symm hs

theorem Listed.tail (h : Listed X S m x (a::v)) :
    Listed X S m (x + a.change) v := by
  change Listed X S m x ([a] ++ v) at h
  simpa [step_effect,zero_effect] using h.suffix

def Again (S : Finset (Fin d)) (x : Row d) (w : List (Arc d)) (p : ℕ) :=
  ∃ u a v, w = u ++ a::v ∧ u ≠ [] ∧ project S a.src (x + effect u) = project S p x

theorem Listed.drop (h : Listed X S m x (a::v)) (hn : ¬Again S x (a::v) a.src) :
    Listed (X.erase (project S a.src x)) S m (x + a.change) v := by
  intro u b z hu hs
  refine mem_erase.mpr ⟨fun he => hn ?_,h.tail u b z hu hs⟩
  refine ⟨a::u,b,z,by simp [hu],by simp,?_⟩
  rwa [step_effect,← add_assoc]

end VASS.Ordinary.Travel.Pricing.Tiles
