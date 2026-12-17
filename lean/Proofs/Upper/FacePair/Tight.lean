import Proofs.Upper.FacePair.Rows

/-! Make the variation entry tight, then apply the integral
selection lemma on the resulting face. Each constituent movement
lies in the silent space because the whole visit cone does. -/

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

theorem tight_face (h : Face V (fees I) (allowance p) α v₀) :
    Face V (fees I) (allowance p) α (allowance [v₀.1]) := by
  obtain ⟨hx,he⟩ := (fees_iff ..).mp h.2.1
  rw [allowance_single]
  have hh := (sound_fees I).1 _ hx
  refine ⟨h.1,hh,?_⟩
  intro i hi
  have h₁ := (sound_fees I).2 (v₀.2-variation v₀.1) (sub_nonneg.mpr he) i
  have h₂ : (0,v₀.2-variation v₀.1) = v₀ - (v₀.1,variation v₀.1) := by
    ext <;> simp
  rw [h₂,map_sub,h.2.2 i hi] at h₁
  exact le_antisymm (sub_nonneg.mp h₁) (hh i)

theorem unscale_face (hα : 0 < α)
    (hf : Face V (fees I) (allowance p) β (allowance [α • x])) :
    Face V (fees I) (allowance p) β (allowance [x]) := by
  rw [show [α • x] = scaled α [x] from rfl,allowance_scaled hα.le] at hf
  refine ⟨?_,?_,?_⟩
  · have h := V.smul_mem α⁻¹ hf.1
    simpa only [Prod.smul_fst,inv_smul_smul₀ hα.ne'] using h
  · intro i
    have h := hf.2.1 i
    rw [map_smul,smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hα
  intro i hi
  have h := hf.2.2 i hi
  rw [map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hα.ne'

theorem split_face (hc : ∀ x, I.admits x → x ∈ V)
    (hx : I.admits x) (hy : I.admits y) (he : variation (x+y) = variation x + variation y)
    (h : Face V (fees I) (allowance p) α (allowance [x+y])) :
    Face V (fees I) (allowance p) α (allowance [x]) ∧
    Face V (fees I) (allowance p) α (allowance [y]) := by
  rw [allowance_pair he] at h
  rw [allowance_single,allowance_single] at h ⊢
  have h₁ := (sound_fees I).1 _ hx
  have h₂ := (sound_fees I).1 _ hy
  refine ⟨⟨hc _ hx,h₁,?_⟩,hc _ hy,h₂,?_⟩
  all_goals
    intro i hi
    have hh := h.2.2 i hi
    rw [map_add] at hh
    linarith only [hh,h₁ i,h₂ i]

theorem integral_face_pair :
    ∃ c, ∀ {d P : ℕ} (V : Space d) (I : Letter d P) (D R : Finset (Fin d))
      (p : List (Stock d)) (α : ℝ),
      (∀ x, I.admits x → x ∈ V) → ¬ DeterminesAt V D R I p α →
      ∃ x y, IntegralChange x ∧ IntegralChange y ∧
        Face V (fees I) (allowance p) α (allowance [x]) ∧
        Face V (fees I) (allowance p) α (allowance [y]) ∧
        (∀ i ∈ R, x i = y i) ∧ (∃ i ∈ D, 1 ≤ |x i-y i|) ∧
        travel Finset.univ [x,y] ≤ elementary c (d+2+columnBound d P) := by
  obtain ⟨c,hc⟩ := integral_pair
  refine ⟨c,?_⟩
  intro d P V I D R p α hs hf
  unfold DeterminesAt at hf
  push Not at hf
  obtain ⟨v,w,hv,hw,hr,hd⟩ := hf
  obtain ⟨x,y,_,_,hx,hy,h₁,h₂,h₃,h₄,h₅⟩ :=
    hc d _ I.generates (fun u => Face V (fees I) (allowance p) α (allowance [u]))
      R D v.1 w.1 (Outer.letter_columns d P I)
      (fun _ _ ha _ => unscale_face ha) (fun _ _ => split_face hs)
      ((fees_iff ..).mp hv.2.1).1 ((fees_iff ..).mp hw.2.1).1
      (tight_face hv) (tight_face hw) hr hd
  exact ⟨x,y,h₁,h₂,hx,hy,h₃,h₄,h₅⟩

end VASS.Ordinary.Raw.Terminal.Redemption
