import Proofs.Upper.Preparation.Budget

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel
variable {L D X B V : ℕ} {U : Finset (Fin d)} {i : Fin d}

theorem Limited.of_back (h : Limited (back G) y (back w) i B) (hw : Run G x w y) :
    Limited G x w i B := by
  rintro u v z rfl hu
  exact h _ _ z (back_append u v) (hw.cut_unique hu).reverse

theorem across (h : ReachControl G p q) : ReachControl (back G) q p := by
  obtain ⟨w,hw⟩ := h
  exact ⟨_,hw.reverse⟩

theorem links (h : (Instance.mk x y G).stronglyConnected) :
    Linked G x.pc ∧ Linked (back G) y.pc ∧ ReachControl G y.pc x.pc := by
  let A := Instance.mk x y G
  have hx : A.control x.pc := .inl rfl
  have hy : A.control y.pc := .inr (.inl rfl)
  refine ⟨?_,?_,Instance.traffic h hy hx⟩
  · intro a ha
    have he : A.control a.src := .inr (.inr ⟨a,ha,.inl rfl⟩)
    exact ⟨Instance.traffic h hx he,Instance.traffic h he hx⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have hf : A.control e.dst := .inr (.inr ⟨e,List.mem_reverse.mp he,.inr rfl⟩)
    exact ⟨across (Instance.traffic h hf hy),across (Instance.traffic h hy hf)⟩

theorem preparation : Preparation := by
  obtain ⟨c,hc⟩ := budget
  refine ⟨c,?_⟩
  intro d G x y w S L X hd hl hv hs hw hx hy b
  obtain ⟨h₁,h₂,h₃⟩ := links hs
  have hb := hc d L hd
  rcases prepare hw h₁ h₃ hl hv hx X hb with h | h
  · exact .inl h
  rcases prepare hw.reverse h₂ (across h₃) (by rw [back_length];exact hl)
      (reverse_update hv) hy X hb with ⟨i,hi,he⟩ | he
  · exact .inl ⟨i,hi,he.of_back hw⟩
  exact .inr ⟨h,he⟩

end VASS.Ordinary.Raw
