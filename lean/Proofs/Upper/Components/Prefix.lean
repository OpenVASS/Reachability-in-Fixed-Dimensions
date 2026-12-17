import Proofs.Upper.Components.Inside

namespace VASS.Ordinary

variable {d : ℕ} {G w u : List (Arc d)} {a : Arc d} {p q r : ℕ}
    {x y z : Config d} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

def Journey.prepend (J : Journey d) (x : Config d) (a : Arc d) : Journey d :=
  {J with start := x, word := a::J.word}

theorem Itinerary.prepend (h : Itinerary (J::js) bs y w z) (x : Config d) (a : Arc d) :
    Itinerary (J.prepend x a::js) bs x (a::w) z := by
  cases h with
  | last J => exact .last _
  | step hf h => exact .step hf h

theorem Slot.prepend (h : Slot G J) (ha : a ∈ G) (hf : a.Fires x J.start)
    (hr : ReachControl G a.dst a.src) : Slot G (J.prepend x a) := by
  have hs : SameComponent G J.start.pc a.src := by
    rw [hf.2.1];exact ⟨hr,⟨_,.single ha⟩⟩
  have he := h.full a ha hs (by rw [hf.2.1];exact .self _ _)
  have both (p : ℕ) (hp : (J.prepend x a).instanceOf.control p) :
      J.instanceOf.control p := by
    rcases hp with rfl | ht | ht
    · exact Or.inr (Or.inr ⟨a,he,Or.inl hf.1⟩)
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  refine ⟨.cons he hf h.run,fun p q hp hq => h.strong p q (both p hp) (both q hq),
    h.sub,h.nodup,?_⟩
  intro b hb h₁ h₂
  have hx : SameComponent G J.start.pc (J.prepend x a).start.pc := by
    change SameComponent G _ x.pc
    rw [hf.1];exact hs
  exact h.full b hb (hx.trans h₁) (hx.trans h₂)

theorem Slot.word (h : Slot G J) : Run G J.start J.word J.finish := h.run.mono h.sub

theorem Slot.length_le (h : Slot G J) : J.graph.length ≤ G.length :=
  clamp_length h.nodup h.sub

end VASS.Ordinary
