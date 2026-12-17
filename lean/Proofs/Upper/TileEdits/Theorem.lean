import Proofs.Upper.TileEdits.Copies

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}

theorem Packed.edit (hp : Packed G S p x w q s)
    (ha : ∀ a ∈ as, a.Valid G S) (hs : demand as ≤ s) :
    ∃ y, Walk G p y q ∧ Legal S x y ∧
      (∀ i ∈ S, effect y i = effect w i) ∧ (y ++ as.flatMap Action.erased).Perm w := by
  obtain ⟨y,hy,hl,he,hc⟩ := hp.perform (assign as)
    ((assign_targets ha).le.trans hs) (assign_sound ha)
  refine ⟨y,hy,hl,he,Multiset.coe_eq_coe.mp ?_⟩
  rw [assign_letters ha,add_comm ((assign as).bind Task.extra),← add_assoc,Multiset.coe_add] at hc
  exact add_right_cancel hc

theorem tile_edits : TileEdits := by
  intro d G S p x w q s hp
  exact ⟨hp.part,fun _ => hp.edit⟩

end VASS.Ordinary.Travel.Pricing.Tiles
