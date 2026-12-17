import Proofs.Upper.StoredLabels.Segment

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B U M p q n : ℕ} {G H w u v r c t : List (Arc d)} {x y z : Config d}
    {W F : Finset (Fin d)} {cs : List (List (Arc d))} {f : ℕ → ℕ}

namespace StoredVisit

/-- Insert the k-th return at its own cut and charge its
inventory at the later of the matching endpoints. -/
theorem commit (hu : Run H x u y) (hv : Run H y v z) (he : x.pc = z.pc)
    (hc : Return H W W (marking y) y.pc c) (hf : F ⊆ W)
    (hl : H.length ≤ M) (hp : ∀ a ∈ H, Travel.relabel f a ∈ G)
    (hz : ∀ q b, Walk H q b q → Restores F b) (hg : BoundUpdates G V) :
    Committed G W F (f z.pc) (marking z) (visitCap d M V) (liftRow (effect c)) := by
  have hw := hu.walk
  rw [he] at hw
  have h₁ := hz _ _ (hw.append hv.walk)
  have h₂ (i) (hi : i ∈ F) : stocks x i = marking z i := by
    rw [stocks,marking,(hu.append hv).effect_eq,h₁ i hi,add_zero]
  have h₃ (i) (hi : i ∈ F) : marking y i = (marking z + effect u) i := by
    rw [Pi.add_apply,← h₂ _ hi]
    exact hu.effect_eq _
  have h₄ : Legal F (marking z + effect u) c := by
    intro a b e i hi
    rw [← h₃ i hi]
    exact hc.legal a b e i (hf hi)
  have h₅ : Legal F (marking z + effect u + effect c) v := by
    apply actual hv
    intro i hi
    rw [Pi.add_apply,hc.zero _ (hf hi),add_zero]
    exact h₃ _ hi
  have ht := ((actual hu h₂).append (h₄.append h₅))
  apply support (hw.append (hc.trace.append hv.walk)) ht hl hp hz hg hc.trace _ hc.zero
  exact fun _ e => List.mem_append_right _ (List.mem_append_left _ e)

end StoredVisit
end VASS.Ordinary.Raw.Terminal
