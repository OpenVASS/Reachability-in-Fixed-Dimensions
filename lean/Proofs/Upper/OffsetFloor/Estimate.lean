import Proofs.Upper.OffsetFloor.Distance

/-! FE (4.2). Lift from a subset of full rank with the same
minor bound as in the homogeneous case. The affine error is
bounded by each admissible radius, then by their infimum. -/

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

theorem offset_coordinate (hs : SmallSpace H L) (hr : R ⊆ T)
    (he : rankOn (silentSpace H W) R = rankOn (silentSpace H W) T)
    (hp : ∀ i ∈ T, 0 ≤ x i) (hρ : ρ ∈ radii (silentSpace H W) T x)
    (hi : i₀ ∈ T) :
    x i₀ ≤ ((Shift.cost d L 1+1 : ℕ) : ℝ) * (mass R x + ρ) := by
  obtain ⟨hρ,v,hv,h⟩ := hρ
  have hR : ∀ i ∈ R, 0 ≤ x i := fun _ hi => hp _ (hr hi)
  have hn := mass_nonneg hR
  have hm : ∀ j ∈ R, |v j| ≤ mass R x + ρ := by
    intro j hj
    have hl := abs_le.mp (coordinate_radius h hρ (hr hj))
    have := le_mass hj hR
    rw [abs_le]
    constructor <;> linarith only [this,hl,hn,hR _ hj]
  have hv' := ((rank_iff hr).mp he).bound hs hv (add_nonneg hn hρ) hm i₀ hi
  have hx := (abs_le.mp (coordinate_radius h hρ hi)).2
  push_cast
  linarith only [hx,(le_abs_self _).trans hv',hn]

theorem offset_estimate : OffsetEstimate := by
  let f (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start f
  have hd : Bounds.Within (elementaryFamily f) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hl : Bounds.Within (elementaryFamily f) Prod.snd := h.lower fun _ => Nat.le_add_left ..
  have hm := ((hd.add (.const 1)).mul (hl.add (.const 1))).pow hd
  have hone : Bounds.Within (elementaryFamily f) (fun _ => 1) := .const 1
  obtain ⟨u,hu⟩ := hd.mul ((hone.add (hd.mul (hm.mul hone))).add hone)
  refine ⟨u,?_⟩
  intro d L V T R x hs hr he hp K
  obtain ⟨H,W,hs,rfl⟩ := hs
  have ht : T.card ≤ d := T.card_le_univ.trans (Fintype.card_fin _).le
  have hk : T.card*(Shift.cost d L 1+1) ≤ K :=
    (Nat.mul_le_mul_right _ ht).trans ((hu (d,L)).trans (Nat.le_add_right _ 2))
  apply gap_bound (by unfold K;positivity)
  intro ρ hρ
  have hh := add_nonneg (mass_nonneg (T := R) (x := x) (fun _ hi => hp _ (hr hi))) hρ.1
  calc
    mass T x ≤ ∑ _ ∈ T, ((Shift.cost d L 1+1 : ℕ) : ℝ) * (mass R x + ρ) :=
      Finset.sum_le_sum fun _ hi => offset_coordinate hs hr he hp hρ hi
    _ = ((T.card*(Shift.cost d L 1+1) : ℕ) : ℝ) * (mass R x + ρ) := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh

end VASS.Ordinary.Raw.Terminal.Redemption
