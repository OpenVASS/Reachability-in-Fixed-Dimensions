import Proofs.Upper.Multiple.Independent

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}

theorem Root.repeat (h : Root G a p c) (n : ℕ) : Root G a p (copies c n) := by
  obtain ⟨r,he,hr⟩ := h
  exact ⟨_,he,hr.copies n⟩

theorem root_of_simple (h : SimpleCycle G c) (hs : c ⊆ a) (p : ℕ) : Root G a p c := by
  obtain ⟨⟨r,hr⟩,hne,_⟩ := h
  refine ⟨r,?_,hr⟩
  cases hr with
  | nil => contradiction
  | cons =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hs List.mem_cons_self,rfl⟩)

theorem Batch.bound (h : Batch G a L cs) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (i : Fin d) : (effect cs.flatten i).natAbs ≤ L*L*L := by
  have hs : cs.flatten ⊆ G := by
    intro e he
    obtain ⟨c,hc,he'⟩ := List.mem_flatten.mp he
    obtain ⟨_,hw⟩ := (h.2 _ hc).1.1
    exact hw.subset he'
  exact (effect_bound hs i L (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _
    ((Usable.length h.2 hl).trans (Nat.mul_le_mul_right _ h.1)))

theorem collinear (hl : G.length ≤ L) (hv : BoundUpdates G L) (hc : Batch G a L cs)
    (hu : u ∈ cs) (hs : sameSign (effect u i) (effect cs.flatten i))
    (he : ∀ j, area i j (effect u) (effect cs.flatten) = 0)
    (hb : L*L ≤ B) (hm : L*L*L*L ≤ B) : Multiple G a p B cs := by
  obtain ⟨h₁,h₂⟩ := hc.2 u hu
  have hr := root_of_simple h₁ h₂ p
  refine ⟨(effect u i).natAbs,_,?_,(h₁.size hl hv i).trans hb,
    hr.repeat (effect cs.flatten i).natAbs,?_,?_⟩
  · unfold sameSign at hs;omega
  · rw [copies_length]
    exact (Nat.mul_le_mul (hc.bound hl hv i) (h₁.length_le.trans hl)).trans hm
  · intro l
    rw [effect_copies]
    exact sameSign.scale hs (he l)

end VASS.Ordinary.Raw.Plane
