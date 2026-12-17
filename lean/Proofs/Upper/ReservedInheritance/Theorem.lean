import Proofs.Upper.ReservedInheritance.Route

/-! The inherited level can be raised with constants uniform in
the level. A quadratic bound covers all reciprocal fractions
before the first test. -/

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
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

theorem inheritance : Inheritance := by
  intro g
  obtain ⟨k,hk⟩ := one_slot g
  have h := elementary_start (id : ℕ → ℕ)
  have h₂ := (h.add (.const 1)).mul (h.add (.const 1))
  obtain ⟨u,hu⟩ := h₂.pair ((h.add (.const 1)).mul (h₂.elementary k))
  refine ⟨u,?_⟩
  intro e f
  obtain ⟨w,hw⟩ := hk e f
  refine ⟨w,?_⟩
  intro r c hr he hc ih rule d L a b X h G A H Z T x m sc V hs hd hb ho hp hz hX
  let M := (L+1)*(L+1)
  let μ := fun t => price w (M+t)
  have hl := square_le L
  have hX' := (price.pad he le_rfl).trans hX
  have hm : M ≤ X := (hu L).1.trans hX'
  have hi : (L+1)*elementary k M ≤ X := (hu L).2.trans hX'
  have hn : L+1 ≤ X := (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans hm
  have hμ : Monotone μ := fun _ _ h => price.mono le_rfl (Nat.add_le_add_left h _)
  have go (R : ℕ → ℕ) (hR : Monotone R) :
      Z.AtSlot G A V T L c (r-1) μ R (elementary k M) := by
    intro i l y t hslot ho' hp' hz'
    exact hw G A H _ T y t R hr ih rule (scene_mono sc hl) (hs.mono hl) hd hslot ho' hp'
      (hz'.units (le_refl 1) (Nat.succ_pos _)) hR
  exact Choice.finish (fun R hR => interval (go R hR) hμ hR sc hb ho hp hz)
    (by omega) hi hn (fun t => selectionCost.mono hc (by omega) le_rfl (Nat.add_le_add_right hm t))

theorem Inherited.raise (ih : Inherited e c j) (he : e ≤ e') : Inherited e' c j := by
  intro d L a b X h G A H Z T x m sc V hs hd hb ho hp hz hX
  exact ih G A H Z T x m sc hs hd hb ho hp hz ((price.mono he le_rfl).trans hX)

end Reservation

theorem from_word_step : FromWordStep := by
  rintro ⟨g,hg⟩
  obtain ⟨u,hu⟩ := Reservation.inheritance g
  obtain ⟨v,b,hv⟩ := Reservation.inherited_base
  let e := u+v
  obtain ⟨f,a,hw⟩ := hg e
  obtain ⟨w,hw'⟩ := hu e f
  let c := a+b+w
  have hb : b ≤ c := by unfold c;omega
  have ha : a ≤ c := by unfold c;omega
  have hi : ∀ j, 2 ≤ j → Reservation.Inherited e c j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base =>
      intro d L i l X h
      exact Reservation.Inherited.raise (hv c hb) (Nat.le_add_left ..)
    | succ j hj ih =>
      have hr : 3 ≤ j+1 := by omega
      intro d L i l X h
      exact hw' _ _ hr (Nat.le_add_right ..) (Nat.le_add_left ..) ih (hw _ _ hr ha ih)
  exact ⟨c,f,g,fun r hr => hw _ _ hr ha (hi _ (by omega))⟩

end VASS.Ordinary.Raw.Terminal.Redemption
