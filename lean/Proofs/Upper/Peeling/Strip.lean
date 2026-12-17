import Proofs.Upper.Peeling.Make

namespace VASS.Ordinary.Raw.Reward.Layers

open Peel

theorem moving_strip : MovingStrip := by
  intro n L T p q X Y d g m hp hq hs hg hv hm hG
  obtain ⟨I,hI,A,x,y,r,ha,hr,h₁,h₂,hx,hy,he⟩ := peeling n L T p q X Y d g m hp hq hs hg hv hm
  let Q := ∑ i, A i
  have h₀ : load Q ≤ X+Y := by
    have := Nat.le_mul_of_pos_left Q.1 hp
    have := Nat.le_mul_of_pos_left Q.2.1 hq
    change X = x+p*Q.1 at hx
    change Y = y+q*Q.2.1 at hy
    unfold load;omega
  have ht : ((surplus (Layers.span n L)+load Q*L : ℕ) : ℤ) < score g Q.2.2 n := by
    have hb := score_bound hg h₂ le_rfl
    have heq := value_eq (Q := Q) he g
    have := Nat.mul_le_mul_right L h₀
    unfold fee at hG
    omega
  obtain ⟨P,S,v,hp',hp'',hS,hm',hd',hg'⟩ := profile_reduction n L d g A hg ha ht
  exact ⟨_,v,Peel.small h₁ h₂ hp'' p q S,hS,supports hr hp' hS,
    holds hp hq hx hy he hm' hd' hg'⟩

end VASS.Ordinary.Raw.Reward.Layers
