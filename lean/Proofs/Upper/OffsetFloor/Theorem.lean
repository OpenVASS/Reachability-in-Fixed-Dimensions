import Proofs.Upper.OffsetFloor.Estimate

/-! Raise the given floor if the opening is itself very high.
Either every determining subset has a usable floor or the
whole word has bounded travel and stock in units of the gap. -/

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
variable {i₀ : Fin d} {a₀ b₀ c₀ α₀ α₁ : ℝ}

theorem prefix_mass (hu : u <+: m) (T : Finset (Fin d)) (x : Stock d) :
    |mass T (x+u.sum) - mass T x| ≤ travel T m := by
  rw [mass_add,add_sub_cancel_left]
  obtain ⟨v,rfl⟩ := hu
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [travel_append]
  exact (Finset.sum_le_sum (fun i _ => abs_sum u i)).trans
    (le_add_of_nonneg_right (travel_nonneg ..))

theorem stock_band (hα : 0 < α) (hf : Ledger.Floor T x m α)
    (ht : travel T m ≤ (B : ℝ)*α) :
    ∃ β > 0, Ledger.Floor T x m β ∧ Roof T x m ((1+2*(B : ℝ))*β) ∧
      travel T m ≤ (B : ℝ)*β := by
  let β := max α (mass T x - travel T m)
  have h := le_max_left α (mass T x - travel T m)
  have h₁ : travel T m ≤ (B : ℝ)*β :=
    ht.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  refine ⟨β,hα.trans_le h,?_,?_,h₁⟩
  · intro p hp
    apply max_le (hf p hp)
    linarith only [(abs_le.mp (prefix_mass hp T x)).1]
  intro p hp
  have h₂ : mass T x - travel T m ≤ β := le_max_right ..
  linarith only [(abs_le.mp (prefix_mass hp T x)).2,h₁,h₂]

theorem floor_subset (hm : ∀ v ∈ m, v ∈ V) (hp : Ledger.Paid T x m)
    (hf : Ledger.Floor T x m β) (hk : 0 < k) (hg : 2*(k : ℝ)*gap V T x ≤ β)
    (he : ∀ R ⊆ T, rankOn V R = rankOn V T → ∀ y : Stock d,
      (∀ i ∈ T, 0 ≤ y i) → mass T y ≤ (k : ℝ)*(mass R y + gap V T y)) :
    RankFloor V T x m (β / (2*k)) := by
  intro R hr hrk u hu
  have hv : Represents V T (x+u.sum-(1 : ℝ) • x) :=
    ⟨u.sum,RankEases.sum_mem (fun _ hz => hm _ (hu.subset hz)),by simp⟩
  have h := he R hr hrk (x+u.sum) (hp u hu)
  rw [gap_move zero_lt_one hv,one_mul] at h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hg,h,hf u hu]

theorem offset_floor : OffsetFloor := by
  obtain ⟨u,he⟩ := offset_estimate
  refine ⟨u,?_⟩
  intro d L F V T x m α hs hm hp hα hf ht K B
  obtain ⟨β,hβ,hf',hroof,ht'⟩ := stock_band hα hf ht
  have hk : 0 < K := by unfold K;omega
  have hk' : 0 < 2*(K : ℝ) := by positivity
  have ht'' : travel T m ≤ (1+2*(F : ℝ))*β :=
    ht'.trans (mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) F]) hβ.le)
  have hB : (B : ℝ) = 2*(K : ℝ)*(1+2*F) := by unfold B;push_cast;rfl
  by_cases hg : 2*(K : ℝ)*gap V T x ≤ β
  · left
    refine ⟨_,div_pos hβ hk',floor_subset hm hp hf' hk hg
      (fun R hr hrk y => he V T R y hs hr hrk),?_⟩
    rw [hB,show 2*(K : ℝ)*(1+2*F)*(β/(2*K)) = (1+2*F)*β by field_simp]
    exact ⟨hroof,ht''⟩
  right
  have h₁ := lt_of_not_ge hg
  have h₂ : 0 < gap V T x := pos_of_mul_pos_right (hβ.trans h₁) hk'.le
  have h₃ : (1+2*(F : ℝ))*β ≤ B*gap V T x := by
    rw [hB,mul_comm (2*(K : ℝ)),mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁.le (by positivity)
  exact ⟨h₂,gap_floor hp hm,fun _ hu => (hroof _ hu).trans h₃,ht''.trans h₃⟩

end VASS.Ordinary.Raw.Terminal.Redemption
