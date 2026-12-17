import Proofs.Upper.ShortLoop.Walk
import Proofs.Upper.ShortLoop.Numbers

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

namespace Join

open Bounds

theorem budget : ∃ c, ∀ L, size (L*L)*(L+L) ≤ elementary c L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₁ := h.mul h
  have h₂ := h₁.add h₁
  have h₃ := h₁.mul h₁
  have h₄ := h₃.mul h₂
  have h₅ : Within (elementaryFamily id) (fun L => count (L*L)) :=
    (h₂.add (h₄.add h₄)).add (.const 1)
  exact (((h₁.mul (h₅.add h₂)).add (h₁.mul h₅)).add h₃).mul (h.add h)

end Join

theorem joined_pair : JoinedPair := by
  obtain ⟨b,hb⟩ := Join.budget
  refine ⟨b,?_⟩
  rintro d G L i k σ p q u v hl hv hσ ⟨hu,hv',hi,hj,hg⟩ h₁ h₂ ⟨hp,hq⟩
  obtain ⟨c,hc,hc'⟩ := hp.simple
  obtain ⟨e,he,he'⟩ := hq.simple
  have hm (l : Fin d) : (effect (c++e) l).natAbs ≤ L*L+L*L := by
    rw [effect_append]
    apply (Int.natAbs_add_le ..).trans
    exact Nat.add_le_add
      ((effect_bound hc.subset l L (fun _ h => hv _ h l)).trans
        (Nat.mul_le_mul_right _ (hc'.trans hl)))
      ((effect_bound he.subset l L (fun _ h => hv _ h l)).trans
        (Nat.mul_le_mul_right _ (he'.trans hl)))
  have hh : 0 < effect u i * gain k σ v + -effect v i * gain k σ u := by
    rw [neg_mul,← sub_eq_add_neg]
    exact hg
  obtain ⟨A,C,m,hpos,hlim,hs,hg'⟩ := Join.choose (g := gain k σ u) (h := gain k σ v)
    hi (neg_pos.mpr hj) (hu.size hl hv i)
    (by rw [Int.natAbs_neg];exact hv'.size hl hv i) (hm i)
    (by rw [gain_abs hσ];exact hm k : (gain k σ (c++e)).natAbs ≤ L*L+L*L)
    (by rw [gain_abs hσ];exact hu.size hl hv k) hh
  refine ⟨_,⟨Join.walk (A := A) (C := C) (m := m) h₁ h₂ hc he,?_,?_⟩,?_⟩
  · rw [Join.motion hpos]
    rw [mul_neg,sub_neg_eq_add] at hs
    exact hs
  · rw [Join.earns hpos]
    exact hg'
  · exact (Join.length (hu.length_le.trans hl) (hv'.length_le.trans hl)
      (hc'.trans hl) (he'.trans hl) hpos).trans
      ((Nat.mul_le_mul_right _ hlim).trans (hb L))

end VASS.Ordinary.Raw.Reward
