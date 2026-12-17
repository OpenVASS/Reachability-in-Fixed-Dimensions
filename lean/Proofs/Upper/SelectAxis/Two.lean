import Proofs.Upper.SelectAxis.Opposite

namespace VASS.Ordinary.Raw

open Linear.Ordered
variable {d L M N B D E R F T : ℕ} {J : Journey d}
    {G w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Axis d} {C : Chart d} {a b s t : ℤ}

namespace Selection

theorem unique (hu : Unrelated J F) (hj : Unfunded J F j) (hk : Unfunded J F k)
    (hp : π.Proper J.graph) (hj' : Opposite J.graph π i j B)
    (hk' : Opposite J.graph π i k B) : k = j := by
  obtain ⟨a,b,t,ha,hb,_,_,_,h₁⟩ := hj'
  obtain ⟨c,e,r,hc,he,_,_,_,h₂⟩ := hk'
  by_contra hne
  apply different (t := (c : ℤ)*t - (a : ℤ)*r) hu (Ne.symm hne) hj hk hp (Nat.mul_pos hc hb)
    (Nat.mul_pos ha he)
  intro w hw
  rw [Nat.cast_mul,Nat.cast_mul]
  calc
    _ = (c : ℤ)*((a : ℤ)*effect w i+(b : ℤ)*effect w j) -
        (a : ℤ)*((c : ℤ)*effect w i+(e : ℤ)*effect w k) := by ring
    _ = _ := by rw [h₁ w hw,h₂ w hw];ring

end Selection

theorem two_rule : TwoRule := by
  rintro d J π i j F B hw hp ⟨A,k,C,hA,_,_,_,hm⟩ hu hij hi hj
  have h (l) (hl : Unfunded J F l) (he : i ≠ l) :=
    Selection.opposite hu he hi hl hp hA (hm l (hl.motion hw).le).1
  have hh := h j hj hij
  refine ⟨⟨hij,hi,hj,?_⟩,hh⟩
  intro l hl
  by_cases e : l = i
  · exact .inl e
  exact .inr (Selection.unique hu hj hl hp hh (h _ hl (Ne.symm e)))

end VASS.Ordinary.Raw
