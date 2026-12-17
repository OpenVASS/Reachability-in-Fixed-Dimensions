import Proofs.Upper.FaceResidual.Cost

/-! The additional small payments cost a multiple of the distance.
The remaining allowance can be passed directly to TM §3. -/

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

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}
variable {Λ : Finset (Fee d B)} {X' : ℕ} {es' : List (Visit d P)}

theorem face_residual : FaceResidual := by
  classical
  obtain ⟨c,hc⟩ := signed_rays
  obtain ⟨e,he⟩ := Charge.size c
  refine ⟨e,?_⟩
  intro d P B a b n G A H J R S cs m p α hg hv hs hn hp hi hz hb ha E
  let Λ := Finset.univ.filter (fun j => fees J j (allowance m) < α)
  have hr := hc d n _ _ _ cs _ (Retain.letter_columns d P) hn hp
  obtain ⟨q,t,hq,ht,hh,hr',he',hw⟩ := Charge.separate (Λ := Λ) hs hr hz
  refine ⟨q,t,hq,ht,hh,fun v h i hi' => Charge.keep_silent hh
    (fun w hw => hi w hw i hi') v h,?_,hr',?_,?_⟩
  · intro i h
    have h' := congrFun hh.1 i
    rwa [List.sum_append,Pi.add_apply,hr' i h,add_zero,hz i h] at h'
  · have hl := Charge.bill_le ha hb (Λ := Λ) (fun _ hj => (Finset.mem_filter.mp hj).2)
    apply hw.trans
    apply le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    rw [← mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (he d n P B)) ha
  exact ⟨Alphabet.sum_mem_space (assigned_silent hg hv ht),
    fees_nonneg (assigned_total hs ht),
    fun j hj => he' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

end VASS.Ordinary.Raw.Terminal.Redemption
