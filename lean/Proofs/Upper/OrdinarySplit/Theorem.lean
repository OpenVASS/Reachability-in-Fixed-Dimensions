import Proofs.Upper.OrdinarySplit.Alphabet

/-! HR class B. The test bound is chosen before both the
inherited price and the bound on travel relative to the floor. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

open Greedy
open Reservation (units units_le units_bound units_nonneg units_add scene_mono)

variable {Ω Ω' : Finset (Mark d P)}
variable {w₀ : ℕ}

theorem plain_step : Step := by
  obtain ⟨g,hg⟩ := marks
  obtain ⟨v,c₀,_,_,hlight⟩ := light_plan
  refine ⟨g,?_⟩
  intro e w
  obtain ⟨u,hu⟩ := rates e w
  let f := w+7+u+v+1
  refine ⟨f,c₀,?_⟩
  intro r c hr hc ih d L a b P G A H T x cs α R sc V hV hd hP hab hv hl hp hα hf hm hR
  suffices Choice G A T x a b (moves cs) c (r-1) (fun B => price f (L+B)) R
      (elementary g (d+P)) 1 by
    intro s t z hw
    simpa only [one_mul] using this s t z hw
  by_cases hT : T.Nonempty
  · have h := split_letters (y := x) hr ih sc hV hd hT hP (hu d L P sc.dim hP) hR
      (Ω := Finset.univ) (by simp) hab hv (fun _ _ => Finset.mem_univ _) hl hp hα hf hm
    apply h.relax
    · rw [Finset.card_univ];exact hg d P
    · exact fun B => price.mono (by unfold f;omega) le_rfl
    intro B
    rw [one_mul]
    let q := w+7+u+v
    have h₁ : pieces L w + cs.length ≤ price q (L+B) :=
      (Nat.add_le_add_left hl _).trans ((pieces_price w L B).trans
        (price.mono (by unfold q;omega) le_rfl))
    exact price.mul h₁ (price.mono (by omega) le_rfl)
  have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
  have hd' : Light (r-1) (rankOn H A.waiting) V T := by
    unfold After at hd
    right;left
    rw [he,Finset.card_empty]
    omega
  have ha := Nat.lt_succ_of_le hab
  have hb := Nat.le_of_succ_le_succ (RankSelection.visits_end hv ha)
  exact inherit_early ((hlight c hc).1 _ (by omega)) sc hd' hb (hv.source ha) hp
    (by unfold f;omega)

theorem plain_word : LongStep := long_step plain_step

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

open Raw.Terminal.Redemption

theorem even_from_renewal : EvenFromRenewal :=
  even_from_joint Plain.plain_step

end VASS.Ordinary
