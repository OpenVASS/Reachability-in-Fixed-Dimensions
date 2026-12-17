import Proofs.Upper.SplitResidual.Rays

/-! Keep the rays with a nonzero tested total. A retained integral
ray pays for its entire physical cost from one unit of tested mass. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Residual

open Ray

variable {J : Type} [Fintype J] {L : List (Form d J)} {z₀ a₀ b₀ c₀ : J → ℝ}


def Part (R : Finset (Fin d)) (L : List (Form d J)) (z₀ : J → ℝ) (E : ℕ)
    (w₀ : J → ℝ) : Prop :=
  ∃ a b, a+b = w₀ ∧ Weak (tests L z₀) a ∧ Weak (tests L z₀) b ∧
    (∀ i ∈ R, value L.sum b i = 0) ∧
    travel Finset.univ (word L a) ≤ E * mass R (variation (value L.sum w₀))

theorem Part.small (h : Small (tests L z₀) B a₀) :
    Part R L z₀ (d * ((L.length+1+1)*B)) a₀ := by
  have hz : Weak (tests L z₀) 0 :=
    ⟨fun _ => le_rfl,fun _ => by simp [evaluate]⟩
  by_cases hs : ∀ i ∈ R, value L.sum a₀ i = 0
  · refine ⟨0,a₀,zero_add _,hz,h.weak,hs,?_⟩
    have hf : travel Finset.univ (word L 0) = 0 := by
      have h₀ : word L 0 = L.map (fun _ => (0:Stock d)) := by
        simp [word,value_zero]
      rw [travel,h₀,expense_zero,mass_zero]
    rw [hf]
    exact mul_nonneg (Nat.cast_nonneg _) (mass_nonneg (fun _ _ => abs_nonneg _))
  push Not at hs
  obtain ⟨i,hi,hv⟩ := hs
  exact ⟨a₀,0,add_zero _,h.weak,hz,fun _ _ => by simp [value_zero],
    (cost h).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (gap h hi hv))⟩

theorem Part.scale (h : Part R L z₀ E a₀) (hα : 0 ≤ α) :
    Part R L z₀ E (α • a₀) := by
  obtain ⟨a,b,rfl,ha,hb,hz,hc⟩ := h
  refine ⟨α • a,α • b,(smul_add ..).symm,weak_scale ha hα,weak_scale hb hα,?_,?_⟩
  · intro i hi
    rw [value_scale,Pi.smul_apply,hz i hi,smul_zero]
  have hv (x : Stock d) : variation (α • x) = α • variation x := by
    ext i
    simp [variation,abs_mul,abs_of_nonneg hα]
  rw [travel,word_scale,expense_scaled hα,mass_scale,value_scale,hv,mass_scale,
    mul_left_comm (E:ℝ)]
  exact mul_le_mul_of_nonneg_left hc hα

theorem Part.add (h : Part R L z₀ E a₀) (g : Part R L z₀ E b₀) :
    Part R L z₀ E (a₀+b₀) := by
  obtain ⟨a,b,rfl,ha,hb,hz,hc⟩ := h
  obtain ⟨c,d,rfl,hc',hd,hw,he⟩ := g
  refine ⟨a+c,b+d,add_add_add_comm ..,weak_add ha hc',weak_add hb hd,?_,?_⟩
  · intro i hi
    rw [value_add,Pi.add_apply,hz i hi,hw i hi,add_zero]
  rw [travel,cost_add ha hc',mass_add,total_add (weak_add ha hb) (weak_add hc' hd),
    mass_add,mul_add]
  exact add_le_add hc he

theorem separate (h : Conic (Small (tests L z₀) B) z₀) :
    Part R L z₀ (d * ((L.length+1+1)*B)) z₀ := by
  apply h.induction (Q := Part R L z₀ (d * ((L.length+1+1)*B)))
  · exact Part.small ⟨fun _ => le_rfl,fun _ => ⟨0,Nat.zero_le _,by simp [evaluate]⟩⟩
  intro w y a hw hy ha
  exact ((Part.small hw).scale ha).add hy

end Residual
end VASS.Linear.Ledger
