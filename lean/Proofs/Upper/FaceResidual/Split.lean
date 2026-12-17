import Proofs.Upper.FaceResidual.Fee

/-! Collect the integral generators that touch one of the given
rows. The others retain the tested zero total. -/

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

namespace Charge

def Split (J : Letter d B) (Λ : Finset (Fee d B)) (k : ℕ) (R : Finset (Fin d))
    (cs : List (Visit d P)) (p : List (Stock d)) :=
  ∃ q t, Assigned Visit.letter Letter.generates cs q ∧
    Assigned Visit.letter Letter.generates cs t ∧ Preserves p (q++t) ∧
    (∀ i ∈ R, t.sum i = 0) ∧
    (∀ i ∈ Λ, fees J i (allowance t) = 0) ∧ travel Finset.univ q ≤ k*bill J Λ p

theorem blank (cs : List (Visit d P)) (p : List (Stock d)) :
    let t := cs.map (fun _ => (0 : Stock d))
    Preserves p (p++t) ∧ Preserves p (t++p) ∧ allowance t = 0 ∧ t.sum = 0 ∧
      travel Finset.univ t = 0 := by
  intro t
  have hh : t.sum = 0 := by simp [t]
  have ht : expense t = 0 := expense_zero cs
  refine ⟨⟨by rw [List.sum_append,hh,add_zero],by rw [expense_append,ht,add_zero]⟩,
    ⟨by rw [List.sum_append,hh,zero_add],by rw [expense_append,ht,zero_add]⟩,
    Prod.ext hh ht,hh,?_⟩
  rw [travel,ht,mass_zero]

theorem small (hc : Subcones J cs) (ha : Assigned Visit.letter Letter.generates cs p)
    (hi : ∀ v ∈ p, IntegralChange v) (hb : travel Finset.univ p ≤ (k : ℝ))
    (hr : ∀ i ∈ R, p.sum i = 0) : Split J Λ k R cs p := by
  have h := assigned_total hc ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := blank cs p
  have hz := Assigned.zero Visit.letter Letter.generates cs
  by_cases he : ∀ i ∈ Λ, fees J i (allowance p) = 0
  · exact ⟨_,_,hz,ha,h₂,hr,he,h₅.le.trans (mul_nonneg (Nat.cast_nonneg _) (nonneg h))⟩
  refine ⟨_,_,ha,hz,h₁,fun i _ => by rw [h₄];rfl,fun i _ => by rw [h₃,map_zero],?_⟩
  exact hb.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (unit h hi he))

theorem Split.scale (h : Split J Λ k R cs p) (hα : 0 ≤ α) : Split J Λ k R cs (scaled α p) := by
  obtain ⟨q,t,hq,ht,hp,hz,hf,hw⟩ := h
  refine ⟨_,_,hq.scale hα,ht.scale hα,?_,?_,?_,?_⟩
  · simpa only [scaled,List.map_append] using scaled_preserves hp hα
  · intro i hi
    rw [sum_scaled,Pi.smul_apply,hz i hi,smul_zero]
  · intro i hi
    rw [allowance_scaled hα,map_smul,hf i hi,smul_zero]
  rw [weighted_travel hα,Charge.scale _ _ _ hα,mul_left_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left hw hα

theorem Split.add (h : Split J Λ k R cs p) (g : Split J Λ k R cs q) (hc : Subcones J cs)
    (ht : Together p q t) (he : expense t = expense p + expense q) :
    Split J Λ k R cs t := by
  obtain ⟨u,v,hu,hv,hp,hz,hf,hw⟩ := h
  obtain ⟨u',v',hu',hv',hq,hz',hf',hw'⟩ := g
  obtain ⟨s,hs,ha⟩ := hu.add hu'
  obtain ⟨w,hw₀,ha'⟩ := hv.add hv'
  have h₁ : Preserves t (p++q) :=
    ⟨(List.sum_append ..).trans ht.total.symm,by rw [expense_append,he]⟩
  refine ⟨s,w,ha,ha',h₁.trans ((Retain.shuffle hp hq).trans
    (hs.preserves.append hw₀.preserves)),?_,?_,?_⟩
  · intro i hi
    rw [hw₀.total,Pi.add_apply,hz i hi,hz' i hi,add_zero]
  · intro i hi
    have hh := fees_below.mpr (change_budget hw₀.preserves
      (budget_iff.mpr le_rfl : Budget J w w)) i
    have hu₀ : allowance (v++v') = allowance v + allowance v' :=
      Prod.ext (List.sum_append ..) (expense_append ..)
    rw [hu₀,map_add,hf i hi,hf' i hi,add_zero] at hh
    exact le_antisymm hh (fees_nonneg (assigned_total hc ha') i)
  rw [Charge.add _ _ ht he,mul_add]
  exact (mass_le (fun i _ => hs.cost i)).trans (by rw [mass_add]; exact add_le_add hw hw')

end Charge

end VASS.Ordinary.Raw.Terminal.Redemption
