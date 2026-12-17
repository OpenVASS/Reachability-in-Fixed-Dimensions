import Proofs.Upper.Funding.Rate

namespace VASS.Ordinary.Raw.Price

variable {d : ℕ} {J : Journey d} {G : List (Arc d)} {x y : Config d}

theorem minimum (h : ∃ p : Price d, p.Proper G) (x y : Config d) :
    ∃ p : Price d, p.Proper G ∧ ∀ r : Price d, r.Proper G → p.total x y ≤ r.total x y := by
  classical
  have he : ∃ N, ∃ p : Price d, p.Proper G ∧ p.total x y = N := by
    obtain ⟨p,hp⟩ := h
    exact ⟨_,p,hp,rfl⟩
  obtain ⟨p,hp,ht⟩ := Nat.find_spec he
  exact ⟨p,hp,fun r hr => ht.le.trans (Nat.find_min' he ⟨r,hr,rfl⟩)⟩

end VASS.Ordinary.Raw.Price
