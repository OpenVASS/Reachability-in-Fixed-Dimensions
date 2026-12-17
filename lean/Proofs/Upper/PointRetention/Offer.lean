import Statements.PointRetention
import Proofs.Upper.CriticalRenewal.Theorem
import Proofs.Upper.PhysicalRetention.Theorem
import Proofs.Upper.ShortStep.Even

/-! Apply the physical price bound at one position. We open with
the negative part of the change and request the positive part.
Consequently the new movement dominates the old one on every test. -/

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

theorem point_offer (hg : BoundUpdates G L) (hu : 1 ≤ U) (hk : 10*U ≤ k)
    (hc : PricesAt G A.waiting T P L U) (hv : OfferedAt G A a x)
    (hi : ∀ z, OfferedAt G A a z → I.admits z) :
    ∃ y, OfferedAt G A a y ∧ Budget I [x] [y] ∧
      (∀ i ∈ T, x i ≤ y i) ∧ travel Finset.univ [y] ≤ k * travel T [x] := by
  obtain ⟨z,hz,ho⟩ := hv
  let S : Positions d 1 P := ⟨G,A.waiting,I,fun _ => z,fun _ => x⟩
  have hs : S.Valid := ⟨fun _ => ho,fun _ v h => hi v ⟨z,hz,h⟩⟩
  let b : Stock d := fun i => max (-x i) 0
  let y := b+x
  have hb : ∀ i ∈ T, 0 ≤ b i := fun _ _ => le_max_right ..
  have hy : ∀ i ∈ T, 0 ≤ y i := by
    intro i _
    exact neg_le_iff_add_nonneg.mp (le_max_left (-x i) 0)
  have h₁ : List.ofFn S.old = [x] := by simp [List.ofFn_succ,S]
  have hp : Ledger.Paid T b (List.ofFn S.old) := h₁.symm ▸ Ledger.Paid.single hb hy
  have he : ∀ i ∈ T, y i ≤ (b+(List.ofFn S.old).sum) i := by rw [h₁,List.sum_singleton]; exact fun _ _ => le_rfl
  obtain ⟨f,hf,ht,hm,hw⟩ := physical_plan hs hg hp hy he hu hk (hc S b y rfl rfl hs)
  have h₂ : List.ofFn f = [f 0] := by simp [List.ofFn_succ]
  rw [h₁,h₂] at ht
  rw [h₂] at hm hw
  refine ⟨f 0,⟨z,hz,hf 0⟩,ht,?_,?_⟩
  · intro i hi
    have he := hm.exit i hi
    simpa only [y,List.sum_singleton,Pi.add_apply,add_le_add_iff_left] using he
  have h₃ : mass T y ≤ travel T [x] := by
    apply mass_le
    intro i _
    simp only [y,Pi.add_apply,b,expense_cons,expense_nil,Pi.zero_apply,add_zero,Selection.variation]
    rw [← max_add_add_right,neg_add_cancel,zero_add]
    exact max_le (abs_nonneg _) (le_abs_self _)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg k))
  linarith only [hw,travel_nonneg Finset.univ [f 0]]

theorem budget_pair (hp : Budget I p u) (hq : Budget I q v) :
    Budget I (p++q) (u++v) := by
  rw [budget_iff,spent_append,spent_append]
  exact add_le_add (budget_iff.mp hp) (budget_iff.mp hq)

theorem point_list (hg : BoundUpdates G L) (hu : 1 ≤ U) (hk : 10*U ≤ k)
    (hc : PricesAt G A.waiting T P L U) (ho : OfferedList G A a b m)
    (hi : ∀ l, a ≤ l → l ≤ b → ∀ z, OfferedAt G A l z → I.admits z) :
    ∃ t, OfferedList G A a b t ∧ Budget I m t ∧ Dominates T m t ∧
      travel Finset.univ t ≤ k * travel T m := by
  induction ho with
  | nil h => exact ⟨[],.nil h,budget_iff.mpr le_rfl,.nil,by simp⟩
  | @cons a b l x m ha hb hx _ ih =>
    obtain ⟨y,hy,ht,he,hv⟩ := point_offer hg hu hk hc hx (hi l ha hb)
    obtain ⟨t,ho,hb',hd,hw⟩ := ih (fun i h => hi i (ha.trans h))
    refine ⟨_,.cons ha hb hy ho,budget_pair ht hb',.cons he hd,?_⟩
    rw [travel_cons _ _ t,travel_cons _ _ m,mul_add]
    exact add_le_add hv hw

theorem point_retention : PointRetention := by
  obtain ⟨e,he,hp⟩ := uniform_prices
  refine ⟨e+10+1,?_⟩
  intro d L P G A H T C sc hP hv
  have h₁ : 1 ≤ price e L := (show 1 ≤ L+e by omega).trans (selectionCost.ge ..)
  have h₂ : 10*price e L ≤ price (e+10+1) L :=
    (Nat.mul_le_mul_left 10 (price.mono (Nat.le_add_right ..) le_rfl)).trans
      (selectionCost.product (by decide : 2 ≤ 3) (by omega))
  obtain ⟨q,ho,hb,hd,hw⟩ := point_list sc.updates h₁ h₂
    (hp G A.waiting T P L sc.dim hP sc.length sc.updates) hv.source hv.include_moves
  exact ⟨_,valid_replace hv ho,rfl,rfl,rfl,hb,hd,hw⟩

end VASS.Ordinary.Raw.Terminal.Redemption
