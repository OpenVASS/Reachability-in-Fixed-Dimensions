import Proofs.Upper.Trim.Column
import Proofs.Upper.Trim.Reserve

namespace VASS.Ordinary.Raw.Reward

open Chain Rounding
variable {d m L M N B D E F K T X H p q r : ℕ} {J : Journey d}
    {G W w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Chart d} {σ : ℤ} {z : Row d}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y : Config d}

open Bounds Interior

theorem trim : Trim := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₀ := h.mul h
  have h₁ := (h.add h₀).add (h.mul (h₀.mul (.const 2)))
  obtain ⟨c,hc⟩ := (Within.const 1).add (h₁.mul (h.add (.const 1)).expansion_bound)
  refine ⟨c,?_⟩
  intro d m G x y C W u z n L X N q hL hd hl hv hC hm hw hW hu hz hX hU hq hn hr he
  obtain ⟨r,hb,he'⟩ := Trim.reserve hm hC hl hv hw hW hu hX hU hq hn hr he
  obtain ⟨P,s,hP,hs,he''⟩ := Trim.reduce hL hd hm (fits_values hC hl hv) hz hb
  refine ⟨P,(fun _ => q) + s,hP,fun t => ⟨Nat.le_add_right ..,?_⟩,fun i => ?_⟩
  · have h₂ : 1 + Trim.cost L * expansion (L+1) ≤ elementary c L := hc L
    apply le_trans (Nat.add_le_add hq (hs t))
    apply le_trans _ (Nat.mul_le_mul_left X h₂)
    rw [mul_add,mul_one,mul_assoc]
  · rw [volume_add]
    have h := hn i
    rw [he',he''] at h
    omega

end VASS.Ordinary.Raw.Reward
