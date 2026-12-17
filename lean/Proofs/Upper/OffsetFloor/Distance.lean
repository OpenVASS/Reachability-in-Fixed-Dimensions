import Statements.OffsetFloor
import Proofs.Upper.ExactOpening.Theorem
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A direct finite-dimensional characterization of zero distance,
using the double annihilator of the tested image. -/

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

theorem coordinate_radius (h : ∑ i ∈ T, (x i - y i)^2 ≤ α^2) (ha : 0 ≤ α)
    (hi : i₀ ∈ T) : |x i₀ - y i₀| ≤ α :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun j => (x j-y j)^2)
    (fun _ _ => sq_nonneg _) hi).trans h) ha

theorem gap_bound (hc : 0 < c₀)
    (h : ∀ ρ ∈ radii V T x, a₀ ≤ c₀ * (b₀ + ρ)) :
    a₀ ≤ c₀ * (b₀ + gap V T x) := by
  apply (div_le_iff₀' hc).mp
  apply sub_le_iff_le_add'.mp
  apply le_csInf (radii_nonempty ..)
  exact fun ρ hρ => sub_le_iff_le_add'.mpr ((div_le_iff₀' hc).mpr (h ρ hρ))

theorem gap_mono (h : R ⊆ T) : gap V R x ≤ gap V T x := by
  apply le_csInf (radii_nonempty ..)
  rintro r ⟨hr,z,hz,he⟩
  exact gap_le ⟨hr,z,hz,(Finset.sum_le_sum_of_subset_of_nonneg
    h (fun _ _ _ => sq_nonneg _)).trans he⟩

theorem gap_mass (h : ∀ i ∈ T, 0 ≤ x i) (V : Space d) : gap V T x ≤ mass T x := by
  apply gap_le
  exact ⟨mass_nonneg h,0,V.zero_mem,by
    simpa only [Pi.zero_apply,sub_zero] using Finset.sum_sq_le_sq_sum_of_nonneg h⟩

theorem gap_floor (hp : Ledger.Paid T x p) (hm : ∀ z ∈ p, z ∈ V) :
    Ledger.Floor T x p (gap V T x) := by
  intro u hu
  have hv : Represents V T (x+u.sum-(1 : ℝ) • x) :=
    ⟨u.sum,RankEases.sum_mem (fun _ hz => hm _ (hu.subset hz)),by simp⟩
  exact (show gap V T x = gap V T (x+u.sum) by simpa using (gap_move zero_lt_one hv).symm).le.trans
    (gap_mass (hp u hu) _)

theorem dual_gap (f : Module.Dual ℝ (Stock d)) (hf : f ∈ (V.map (mask T)).dualAnnihilator)
    (hx : gap V T x = 0) : f (mask T x) = 0 := by
  let e (i : Fin d) : Stock d := fun j => if j = i then 1 else 0
  let K := ∑ i, |f (e i)|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : |f (mask T x)| ≤ (K+1) * (0+gap V T x) := by
    apply gap_bound (by positivity)
    rintro ρ ⟨hρ,v,hv,hr⟩
    have hz := (Submodule.mem_dualAnnihilator _).mp hf _ ⟨_,hv,rfl⟩
    let y := mask T x - mask T v
    have he : f (mask T x) = f (∑ i, y i • e i) := by
      have heq : ∑ i, y i • e i = y := by
        funext i
        simp [Finset.sum_apply,e]
      rw [heq,show y = mask T x - mask T v from rfl,map_sub,hz,sub_zero]
    rw [he,map_sum,zero_add]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ)
    rw [show K = ∑ i, |f (e i)| from rfl,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hy : |y i| ≤ ρ := by
      by_cases hi : i ∈ T
      · simpa [y,mask_apply,hi] using coordinate_radius hr hρ hi
      simpa [y,mask_apply,hi] using hρ
    rw [map_smul,smul_eq_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  exact abs_nonpos_iff.mp (by simpa [hx] using h)

theorem vanishing_gap : VanishingGap := by
  intro d V T x
  refine ⟨fun hx => ?_,Represents.zero⟩
  have h : mask T x ∈ V.map (mask T) :=
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
      (fun f hf => dual_gap f hf hx)
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,fun i hi => ?_⟩
  simpa [mask_apply,hi] using congrFun he.symm i

end VASS.Ordinary.Raw.Terminal.Redemption
