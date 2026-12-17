import Proofs.Upper.RankSelection.Base

/-! HD (3) on the critical sums. First choose the constant for the
entry allowance, which covers the base prices and the number of
outer tests. Only then choose the constant for the local updates. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

theorem positive_selection : PositiveSelection := by
  obtain ⟨g,hg⟩ := one_slot
  obtain ⟨a,b,ha⟩ := base
  have he := elementary_start (id : ℕ → ℕ)
  obtain ⟨u,hu⟩ := ((he.add (.const 1)).mul (he.elementary g)).add
    (((Bounds.Within.const 4).mul he).add (.const 2))
  let e := a+u
  obtain ⟨f,hf⟩ := hg e
  let c := b+f
  refine ⟨e,c,?_⟩
  intro j hj
  induction j,hj using Nat.le_induction with
  | base =>
    intro d L i l X h G A H T x m sc V hs hz hd hb ho hx hp hX
    exact ha c (Nat.le_add_right ..) G A H T x m sc hs hz hd hb ho hx hp
      ((price.mono (Nat.le_add_right ..) le_rfl).trans hX)
  | succ j hj ih =>
    intro d L i l X h G A H T x m sc V hs hz hd hb ho hx hp hX
    have hl := (price.base ..).trans hX
    have h₀ : (L+1)*elementary g L+(4*L+2) ≤ X :=
      (hu L).trans ((price.pad (Nat.le_add_left ..) le_rfl).trans hX)
    by_cases ht : rankOn V T ≤ 1
    · exact line (by omega) sc ht hz ho hp hl (by omega)
    let μ := fun B => price f (L+B)
    have hμ : Monotone μ := fun _ _ h => price.mono le_rfl (Nat.add_le_add_left h _)
    have go (R : ℕ → ℕ) (hR : Monotone R) : AtSlot G A H T c j μ R (elementary g L) := by
      intro i l y t hslot ho' hy hp'
      exact hf (r := j+1) G A H T y t R (by omega) ih sc hs hz (by change 0 < rankOn V T;omega)
        hd hslot ho' hy hp' hR
    refine Choice.finish (fun R hR => interval (go R hR) hμ hR sc.space sc.length sc.run
      hb ho hx hp) (by omega) (by omega) (by omega) ?_
    exact fun t => selectionCost.mono (Nat.le_add_left ..) (by omega) le_rfl
      (Nat.add_le_add_right hl t)

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
