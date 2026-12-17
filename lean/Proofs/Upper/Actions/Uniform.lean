import Proofs.Upper.Actions.Realize

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}
variable {tag : Arc d → Bool} {f : Arc d → List (Arc d)} {Q : ℕ}


theorem action_access : ActionAccess := by
  obtain ⟨c,hc⟩ := first_hit
  refine ⟨c,?_⟩
  intro d G tag p q l z N X T Q H S I x b w W hN hl hv hn ht hp hx hb hf h
  obtain ⟨g,hg⟩ := hc _ _ _ _ _ _ _ (T+Q) _ _ _ _ _ _
    hN hl hv hn ht hp hx hb h
  refine ⟨g,hg.direction,fun R hr => ?_⟩
  obtain ⟨v,hs,hm⟩ := hg.travel (R+Q) (Nat.add_le_add_right hr _)
  refine ⟨v,hs.walk,hf _ _ _ _ hs.walk h.walk,hm.shift hg.direction.norm,?_⟩
  intro f he
  exact ((hs.increase (b' := x) (fun _ _ => min_le_left ..)).realize hf he h.inside h.hits)

end VASS.Ordinary.Travel
