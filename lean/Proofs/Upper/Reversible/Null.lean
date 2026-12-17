import Statements.Reversible
import Proofs.Upper.VisitRule.Theorem

/-! A bounded positive integral combination of the complete cycle
list whose displacement is zero. It can be added at any scale. -/

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

open Linear

structure Neutral (C : I → List (Arc d)) (r : I → ℕ) (k : ℕ) : Prop where
  pos : ∀ i, 1 ≤ r i
  small : ∀ i, r i ≤ k
  zero : ∀ j, volume C r j = 0

theorem neutral (hc : Catalogue G C) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) (hp : NoPrice G)
    (hb : marginSize d (Fintype.card I) (L*L) ≤ k) : ∃ r, Neutral C r k := by
  have ha : Fits (L*L) (values C) := by
    intro j i
    obtain ⟨_,hw⟩ := (hc.simple i).1
    exact (effect_bound hw.subset j L (fun _ hm => hv _ hm j)).trans
      (Nat.mul_le_mul_right _ ((hc.simple i).length_le.trans hl))
  have h := margin_alternative _ _ 1 (fun _ => 0) ha
  simp only [Fintype.card_fin,one_mul,zero_add] at h
  rcases h with ⟨r,hr,he⟩ | ⟨f,_,hf,⟨i,hi⟩,_⟩
  · refine ⟨r,fun i => (he i).1,fun i => (he i).2.1.trans hb,fun j => ?_⟩
    rw [← read_values,hr,read_zero]
  · have hs : CycleNonnegative G f := by
      intro c h
      obtain ⟨i,rfl⟩ := hc.covers c h
      exact hf i
    exact False.elim (hi.ne' (hp f hs _ (hc.simple i)))

theorem Neutral.add (h : Neutral C r k) (n : I → ℕ) (a : ℕ) (j : Fin d) :
    volume C (fun i => n i + a*r i) j = volume C n j := by
  rw [← read_values,read_add,read_smul,read_values,read_values,h.zero,mul_zero,add_zero]

end VASS.Ordinary.Raw.Reversible
