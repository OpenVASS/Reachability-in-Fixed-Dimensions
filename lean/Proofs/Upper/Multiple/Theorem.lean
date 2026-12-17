import Proofs.Upper.Multiple.Collinear

/-! A positive multiple can be obtained at a visited control
without prescribing any new stock or changing the ambient graph. -/

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}

open Bounds

def major (L : ℕ) :=
  1 + L*L + L*L*L*L + (detSize (L*L)+1) + wordSize L (detSize (L*L))

theorem major_bound : ∃ b, ∀ L, major L ≤ elementary b L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₂ := h.mul h
  have h₄ := h₂.mul h₂
  have hr := h₄.add h₄
  have ht := hr.add (.const 1)
  have hs := ht.add hr
  have hw := (hr.mul h).add (((hs.add hs).add (ht.mul h)).mul h)
  exact ((((Within.const 1).add h₂).add ((h₂.mul h).mul h)).add ht).add hw

theorem planar_multiple : PlanarMultiple := by
  obtain ⟨b,hb⟩ := major_bound
  refine ⟨b,?_⟩
  intro d G a p cs L hl hv hg ha hm hc
  have ht := hb L
  unfold major at ht
  by_cases h : ∀ i, effect cs.flatten i = 0
  · exact ⟨1,[],Nat.zero_lt_one,by omega,⟨p,ha.start,.nil _⟩,Nat.zero_le _,fun i => by simp [h]⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,hu,hs⟩ := pick hi
  by_cases he : ∀ j, area i j (effect u) (effect cs.flatten) = 0
  · exact collinear hl hv hc hu hs he (by omega) (by omega)
  push Not at he
  obtain ⟨j,hj⟩ := he
  exact independent hl hv hg ha hm hc hu (by unfold sameSign at hs;omega) hj (by omega) (by omega)

end VASS.Ordinary.Raw.Plane
