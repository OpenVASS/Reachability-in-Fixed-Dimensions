import Proofs.Upper.SignedObservation.Columns

/-! The integral estimate is homogeneous and additive under
conformal sums. Apply it to a single vector, the aggregate of
the nonnegative weighted list, so only its net change is charged. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}
variable {w₀ : ℕ} {Γ' : Finset (Letter d P)}
variable {B₀ Y₀ : ℕ}
variable {e₀ f₀ f₁ j₁ b₁ : ℕ}
open Linear.Selection
variable {J₀ : Letter d B₀} {O : Finset (Fin d)}
    {Λ₀ : Finset (Fee d B₀)} {ls : List Unit}

theorem signed_blend_bound
    (h : SignedBlend id (fun _ : Unit => Column V J₀ P) k ls p)
    (hf : ∀ v, Face V (fees J₀) (allowance m) β v → (∀ i ∈ T, v.1 i = 0) →
      ∀ i ∈ O, v.1 i = 0)
    (hΛ : ∀ j, fees J₀ j (allowance m) < β → j ∈ Λ₀) :
    travel O [p.sum] ≤ k * (travel T [p.sum] + Charge.bill J₀ Λ₀ p) := by
  induction h with
  | small h hi hb => exact signed_small h hi hb hf hΛ
  | @scale p α ha _ ih =>
    have he : [(scaled α p).sum] = scaled α [p.sum] := by
      rw [sum_scaled];rfl
    rw [he,weighted_travel ha,weighted_travel ha,Charge.scale _ _ _ ha,
      ← mul_add,mul_left_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_left ih ha
  | @add p q r _ _ ht he hv ih ih' =>
    have h₀ (U : Finset (Fin d)) : travel U [r.sum] = travel U [p.sum] + travel U [q.sum] := by
      rw [mass_single,mass_single,mass_single,hv,mass_add]
    rw [h₀,h₀,Charge.add _ _ ht he,add_add_add_comm,mul_add]
    exact add_le_add ih ih'

theorem signed_size (c : ℕ) : ∃ e, ∀ d P W D, d ≤ D → P ≤ D → W ≤ D+1 →
    elementary c (d+1+columnBound d P) * (Fintype.card (Fee d W)+1) ≤ price e D := by
  let I := {p : ℕ × ℕ × ℕ × ℕ // p.1 ≤ p.2.2.2 ∧ p.2.1 ≤ p.2.2.2 ∧ p.2.2.1 ≤ p.2.2.2+1}
  let X (p : I) := p.val.2.2.2
  have h := RR.start X
  have hd : Within (RR.family X) (fun p => p.val.1) := h.lower fun p => p.property.1
  have hp : Within (RR.family X) (fun p => p.val.2.1) := h.lower fun p => p.property.2.1
  have hw : Within (RR.family X) (fun p => p.val.2.2.1) :=
    (h.add (.const 1)).lower fun p => p.property.2.2
  have h₁ := (budget_bound hd hp).lower
    (fun _ => (rows_large _ _).trans (Nat.le_add_left ..))
  have h₂ := (budget_bound hd hw).lower (fun _ => Nat.le_add_right ..)
  obtain ⟨e,he⟩ := (((hd.add (.const 1)).add h₁).elementary c).mul (h₂.add (.const 1))
  exact ⟨e,fun d P W D hd hp hw => he ⟨(d,P,W,D),hd,hp,hw⟩⟩

theorem signed_observation : SignedObservation := by
  classical
  obtain ⟨c,hc⟩ := signed_rays
  obtain ⟨e,he⟩ := signed_size c
  refine ⟨e,?_⟩
  intro d P D V Z T x z p hd hp hw h β hβ hz hb
  let Λ := Finset.univ.filter (fun i => fees Z.cone i (allowance p) < β)
  let A := elementary c (d+1+columnBound d P)
  let B := Fintype.card (Fee d Z.width)
  have h₁ : SignedBlend id (fun _ : Unit => Column V Z.cone P) A [()] [z] :=
    hc d 1 _ _ _ _ _ (fun _ _ h => h.2.2) le_rfl (.cons hz .nil)
  have h₂ : Face V (fees Z.cone) (allowance p) β 0 :=
    ⟨V.zero_mem,fun _ => (map_zero _).ge,fun _ _ => map_zero _⟩
  have h₃ := signed_blend_bound (m := p) (β := β) (O := Z.older) (T := T) (Λ₀ := Λ)
    h₁ (fun v hv he => h.determines T (Finset.Subset.refl _) hβ v 0 hv h₂ he)
    (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  rw [List.sum_singleton] at h₃
  have hj := gap_nonneg V T x
  have h₄ : Charge.bill Z.cone Λ [z] ≤ B*β :=
    Charge.bill_le hj hb fun _ hi => (Finset.mem_filter.mp hi).2
  have h₅ : travel T [z] + Charge.bill Z.cone Λ [z] ≤ (B+1:ℝ)*(travel T [z] + β) := by
    have h₆ := mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (travel_nonneg T [z])
    linarith only [h₄,h₆,show 0 ≤ β from hj]
  apply h₃.trans
  apply le_trans (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg _))
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (travel_nonneg ..) hj)
  exact_mod_cast he d P Z.width D hd hp hw

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
