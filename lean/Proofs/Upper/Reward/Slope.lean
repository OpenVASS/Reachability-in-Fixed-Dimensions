import Statements.Reward
import Proofs.Upper.Axial.Choose
import Proofs.Upper.Abundance.Theorem

/-! In the absence of a profitable zero stride or a profitable
opposite pair, a single slope dominates every cycle reward. -/

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

theorem gain_abs (hσ : σ.natAbs = 1) (w : List (Arc d)) (k : Fin d) :
    (gain k σ w).natAbs = (effect w k).natAbs := by
  rw [gain,Int.natAbs_mul,hσ,one_mul]

theorem gain_append (σ : ℤ) (u v : List (Arc d)) (k : Fin d) :
    gain k σ (u++v) = gain k σ u + gain k σ v := by
  rw [gain,effect_append,mul_add];rfl

theorem supporting (hl : G.length ≤ L) (i k : Fin d) (σ : ℤ)
    (h : ∃ u, SimpleCycle G u ∧ 0 < effect u i) :
    ∃ u, SimpleCycle G u ∧ 0 < effect u i ∧
      ∀ v, SimpleCycle G v → 0 < effect v i →
        effect u i * gain k σ v ≤ gain k σ u * effect v i := by
  obtain ⟨m,C,hC,_⟩ := list_cycles G hl
  let S := Finset.univ.filter fun z => 0 < effect (C z) i
  have hs : S.Nonempty := by
    obtain ⟨c,hc,he⟩ := h
    obtain ⟨z,rfl⟩ := hC.covers _ hc
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  obtain ⟨z,hz,he⟩ := S.exists_max_image
    (fun t => (gain k σ (C t) : ℚ)/(effect (C t) i : ℚ)) hs
  have hp := (Finset.mem_filter.mp hz).2
  refine ⟨_,hC.simple z,hp,?_⟩
  intro v hv hv'
  obtain ⟨t,rfl⟩ := hC.covers _ hv
  have hf := he t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩)
  have hq := (div_le_div_iff₀ (by exact_mod_cast hv' : (0 : ℚ) < effect (C t) i)
    (by exact_mod_cast hp : (0 : ℚ) < effect (C z) i)).mp hf
  rw [mul_comm (effect (C z) i)]
  exact_mod_cast hq

theorem alternatives : Alternatives := by
  intro d G L i k σ hl hv hσ
  by_cases h : ∃ c, SimpleCycle G c ∧ effect c i = 0 ∧ 0 < gain k σ c
  · exact .inl h
  push Not at h
  right
  by_cases he : ∃ u v, Pair G i k σ u v
  · exact .inl he
  right
  by_cases hp : ∃ u, SimpleCycle G u ∧ 0 < effect u i
  · obtain ⟨u,hu,hu',hm⟩ := supporting hl i k σ hp
    refine ⟨gain k σ u,effect u i,hu',?_,(hu.size hl hv i).trans (Nat.le_succ _),?_⟩
    · rw [gain_abs hσ]
      exact (hu.size hl hv _).trans (Nat.le_succ _)
    intro v hv'
    rcases lt_trichotomy (effect v i) 0 with h₁|h₁|h₁
    · by_contra! hn
      exact he ⟨u,v,hu,hv',hu',h₁,sub_pos.mpr (by rw [mul_comm (effect v i)];exact hn)⟩
    · rw [h₁,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hu'.le (h v hv' h₁)
    · exact hm _ hv' h₁
  push Not at hp
  refine ⟨-((L*L : ℕ) : ℤ),1,by decide,
    by rw [Int.natAbs_neg,Int.natAbs_natCast];omega,by simp,?_⟩
  intro v hv'
  rw [one_mul,neg_mul,← mul_neg]
  rcases (hp v hv').eq_or_lt with hz|hz
  · rw [hz,neg_zero,mul_zero]
    exact h _ hv' hz
  · have hh : (gain k σ v).natAbs ≤ L*L := by rw [gain_abs hσ];exact hv'.size hl hv _
    have hh' := mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ -effect v i)
      (Int.natCast_nonneg (L*L))
    omega

end VASS.Ordinary.Raw.Reward
