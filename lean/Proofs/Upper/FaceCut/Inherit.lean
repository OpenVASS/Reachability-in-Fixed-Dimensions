import Proofs.Upper.FaceCut.Mark
import Proofs.Upper.RankEases.Basic

/-! All stock and marking information survives restriction to either
side of a visit boundary. No change of width is needed. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem Exposed.split (h : Exposed V T β x (cs++ds)) :
    Exposed V T β x cs ∧ Exposed V T β (x+(moves cs).sum) ds := by
  constructor
  · intro us D vs he
    exact h us D (vs++ds) (by rw [he,List.append_assoc,List.cons_append])
  intro us D vs he
  simpa only [moves_append,List.sum_append,add_assoc] using
    h (cs++us) D vs (by rw [he,List.append_assoc])

theorem Y0.split (h : Y0 V T L M A β x (cs++ds)) :
    Y0 V T L M A β x cs ∧ Y0 V T L M A β (x+(moves cs).sum) ds := by
  have hn := h.length
  rw [List.length_append] at hn
  have hf := h.floor
  have hv := h.travel
  have hc := h.cap
  have hs := h.space
  rw [moves_append] at hf hv hc hs
  rw [travel_append] at hv
  obtain ⟨h₁,h₂⟩ := h.marked.split
  have hu : ∀ z ∈ moves cs, z ∈ V := fun z hz => hs z (List.mem_append_left _ hz)
  have hw : ∀ z ∈ moves ds, z ∈ V := fun z hz => hs z (List.mem_append_right _ hz)
  have hx : x+(moves cs).sum ∈ V := V.add_mem h.start (RankEases.sum_mem hu)
  refine ⟨⟨by omega,h.start,h.nonneg,?_,?_,?_,hu,h₁⟩,⟨by omega,hx,h.nonneg,hf.last,?_,?_,hw,h₂⟩⟩
  · exact fun u hp => hf u (List.prefix_append_of_prefix hp)
  · linarith only [hv,travel_nonneg T (moves ds)]
  · exact fun u hp => hc u (List.prefix_append_of_prefix hp)
  · linarith only [hv,travel_nonneg T (moves cs)]
  intro u hp
  simpa only [List.sum_append,add_assoc] using
    hc (moves cs++u) ((List.prefix_append_right_inj (moves cs)).mpr hp)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
