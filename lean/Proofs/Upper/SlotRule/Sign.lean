import Statements.SlotRule
import Proofs.Upper.VisitRule.Theorem

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Store

variable {M N : ℕ}

theorem sign_choice (h : ¬BothSigns G i) :
    ∃ f, (f = Eliminate.unit i ∨ f = -Eliminate.unit i) ∧ CycleNonnegative G f := by
  by_cases hp : ∃ u, SimpleCycle G u ∧ 0 < effect u i
  · refine ⟨_,.inl rfl,?_⟩
    intro c hc
    rw [cost,Eliminate.pair_unit]
    exact le_of_not_gt (fun e => h ⟨hp,c,hc,e⟩)
  · refine ⟨_,.inr rfl,?_⟩
    intro c hc
    have he : cost (-Eliminate.unit i) c = -effect c i := by
      simp [cost,pairing,Eliminate.unit,ite_mul]
    rw [he]
    exact neg_nonneg.mpr (le_of_not_gt fun e => hp ⟨c,hc,e⟩)

theorem priced_site (hw : Run G x w y) (hi : ¬Silent G i) (h : ¬BothSigns G i)
    (hl : Limited G x w i Q) : ∃ f : Row d, (∀ j, (f j).natAbs ≤ 1) ∧ LowCost G w f Q := by
  obtain ⟨f,hf,hh⟩ := sign_choice h
  have he (u : List (Arc d)) : (cost f u).natAbs = (effect u i).natAbs := by
    rcases hf with rfl|rfl <;> simp [cost,pairing,Eliminate.unit,ite_mul]
  refine ⟨f,?_,hh,?_,?_⟩
  · intro j
    rcases hf with rfl|rfl <;> simp [Eliminate.unit] <;> split <;> simp
  · unfold Silent at hi
    push Not at hi
    obtain ⟨u,hu,he'⟩ := hi
    refine ⟨u,hu,lt_of_le_of_ne (hh _ hu) ?_⟩
    have := he u
    omega
  · intro u v e
    rw [he]
    simpa [cost] using limit_cost hw hl u v e

end VASS.Ordinary.Raw
