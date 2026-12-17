import Proofs.Upper.LightPlan.Failure

/-! For small waiting rank test only the end of each component.
The number of components at the start of an inherited call fits
its own entering allowance. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}
variable {Q : Range} {Z : Space d} {B' : ℕ}

open Alphabet

theorem scene_pooled (sc : Scene G A H L) (hl : b ≤ A.word.length)
    (ho : OfferedList G A a b m) : Pooled G A a b L (L+1) := by
  obtain ⟨cs,hcs,hn,ht⟩ := pool_components sc.run sc.updates
    (fun _ h => h.length_le.trans sc.length)
  have hab : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨ds,hds,hd,_,hs⟩ := ht.slice hcs (Nat.zero_le _) hab (Nat.lt_succ_of_le hl) ho
  have h : ds.length ≤ cs.length := by simpa only [List.length_map] using hs.length_le
  exact ⟨ds,hds,h.trans (hn.trans (Nat.succ_le_succ sc.length)),hd⟩

theorem low_projection :
    ∃ e b, ∀ c, b ≤ c → ∀ j, 2 ≤ j → Inherited LowProjection e c j := by
  obtain ⟨u,hu⟩ := old_visits
  obtain ⟨f,hf⟩ := few_visits 3
  refine ⟨3,u+f,?_⟩
  intro c hc j hj
  induction j,hj using Nat.le_induction with
  | base =>
    intro d L a l X h G A H T x m sc hd hl ho hp hX
    have h₀ : L+1 ≤ X := (Nat.add_le_add_left (by decide : 1 ≤ 3) L).trans
      ((selectionCost.ge ..).trans hX)
    have h₁ : L+1+L+L ≤ X := by
      have h' : L+1 ≤ price 1 L := selectionCost.ge ..
      exact (price.add (price.add h' (price.base ..)) (price.base ..)).trans hX
    exact Choice.finish
      (fun R hR => Choice.immediate (hu G A H T x m R sc hd hl ho hp hR) le_rfl
        (fun t => (show 1 ≤ L+1+L+L+t+u by omega).trans (selectionCost.ge ..)))
      le_rfl h₀ (by omega) (fun t => selectionCost.mono (by omega) le_rfl le_rfl
        (Nat.add_le_add_right h₁ t))
  | succ j hj ih =>
    intro d L a l X h G A H T x m sc hd hl ho hp hX
    have h₀ : L+1 ≤ X := (Nat.add_le_add_left (by decide : 1 ≤ 3) L).trans
      ((selectionCost.ge ..).trans hX)
    have ht : ∀ p, p < rankOn H A.waiting → LowProjection j p (silentSpace H A.waiting) T := by
      unfold LowProjection at *
      omega
    have hw := scene_pooled sc hl ho
    exact Choice.finish
      (fun R hR => hf G A H T x m R ih sc le_rfl ht le_rfl hw ho hp hR)
      (by omega) h₀ (by omega) (fun t => selectionCost.mono (by omega)
        (by omega) le_rfl (Nat.add_le_add_right (by omega) t))

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
