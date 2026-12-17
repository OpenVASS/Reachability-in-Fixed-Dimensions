import Proofs.Upper.RankSelection.Omit

/-! The second cumulative test. Failure reduces the projected rank,
and quiet treatment reduces the stock rank. Either answer may be
deferred to the next pair. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

open Alphabet

theorem visit_test (e w : ℕ) :
    ∃ f, w ≤ f ∧ 1 ≤ f ∧
    ∀ {d r c L P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)), 3 ≤ r → Ranked e c (r-1) →
      ∀ sc : Scene G A H L, P ≤ L →
      let V := silentSpace H A.waiting
      SmallKernel V L → (∃ z ∈ V, Available T z) →
      rankOn H A.waiting + rankOn V T ≤ 2*r+1 →
      SelectionTest (held G A T c (r-1)) (silent_entrances H A P sc.space)
        (fun B => price f (L+B)) := by
  obtain ⟨u,hu⟩ := failure_size e
  obtain ⟨v,hv⟩ := visit_cones
  let f := u+w+(v+1)+1
  refine ⟨f,by unfold f;omega,by unfold f;omega,?_⟩
  intro d r c L P G A H T hr ih sc hP V hs hz hd
  refine ⟨fun _ _ he => price.mono le_rfl (Nat.add_le_add_left he _),?_,?_,?_⟩
  · intro B
    have h₁ := (hv d P).2.1
    have h₂ : P + visitCap d P P ≤ elementary v (d+P) :=
      (Nat.add_le_add_right (Nat.le_add_left ..) _).trans h₁
    have h₃ : d+P ≤ L+B+(L+B) := by have := sc.dim;omega
    exact h₂.trans ((elementary_mono _ h₃).trans
      ((selectionCost.pad (by decide : 2 ≤ 3) (le_refl 1) (le_refl v)).trans
        ((selectionCost.doubled (by decide) le_rfl).trans
          (price.mono (by unfold f;omega) le_rfl))))
  · exact fun B => (show 1 ≤ L+B+f by unfold f;omega).trans (selectionCost.ge ..)
  intro B h a l x cs hcs hl hn hf hx hp
  exact hold (failed_plan hr ih sc hs hz hd hl hf (hcs.source (hcs.nonnil hn)) hx hp
    ((hu L B).trans (price.mono (by unfold f;omega) le_rfl))) (List.length_pos_of_ne_nil hn)

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
