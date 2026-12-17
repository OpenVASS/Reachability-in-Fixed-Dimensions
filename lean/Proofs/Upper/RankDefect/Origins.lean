import Proofs.Upper.RankDefect.Budget
import Proofs.Upper.WindowPass.Theorem

/-! At the larger rank only a long top-level graph needs a prescribed
level. A long graph at the other rank has a separate request. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem origins :
    ∃ b, ∀ {d n L r s h U a : ℕ} {top : Bool} (P : Journey d → Prop) (e : Entry)
      (j : Job d) (A : Middle d),
      (top = true → d = 2*r+2) → d ≤ L → e.Fits L → e.cap ≤ n →
      j.tier ≠ .original → Good top (2*r) a P e L j →
      A.Cut j.visit (j.inlet L) (j.outlet L) s h U →
      let B := elementary b (L+s)
      B < h →
      Low j.visit j.active (j.inlet L) (j.outlet L) B ∨
      (∀ C ∈ A.left, Origin j.visit.graph j.space j.active C n L r B) ∧
      (∀ C ∈ A.right, Origin (back j.visit.graph) j.space j.active C n L r B) := by
  obtain ⟨b,hb⟩ := fresh_signs
  refine ⟨b,?_⟩
  intro d n L r s h U a top P e j A mode hd he hn ht hj hs B hB
  obtain ⟨hv,hi⟩ := hj
  unfold Valid at hv
  cases g : j.tier with
  | original => exact (ht g).elim
  | last =>
    simp only [g] at hv
    obtain ⟨_,_,hh,_⟩ := hv
    right
    by_cases hl : j.visit.graph.length ≤ n
    · exact ⟨fun _ _ => .ordinary hh.ge (by omega) hl,
        fun _ _ => .ordinary hh.ge (by omega) (by rwa [back_length])⟩
    exact ⟨fun _ _ => .unknown hh (by omega),
      fun _ _ => .unknown hh (by rw [back_length];omega)⟩
  | framed =>
    simp only [g] at hv
    obtain ⟨_,_,hh,hl,hf⟩ := hv
    by_cases ho : j.visit.graph.length ≤ n
    · exact .inr ⟨fun _ _ => .ordinary (by omega) hh.le ho,
        fun _ _ => .ordinary (by omega) hh.le (by rwa [back_length])⟩
    have htop : top = true := by
      cases top
      · exact (ho (((hi rfl).2 g).trans hn)).elim
      rfl
    have hd' := mode htop
    have hfr := (hf.resolve_left (fun h => ho (h.1.trans hn))).1
    have hj : Supported j.active j.space := active_supported _
    rcases hb j.visit j.space j.active _ _ L s h U A hd hfr hj (j.left L) (j.right L) hs hB
        with h | h | ⟨h₁,h₂⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    obtain ⟨h₃,h₄⟩ := hfr.sides hs
    obtain ⟨h₅,h₆⟩ := letters hl
    exact .inr ⟨fun C hc => .prescribed e.cap hh hd' (by omega) hn he.2.2.2 h₅
        (level_at hs.left h₃ C hc) (h₁.signs C hc),
      fun C hc => .prescribed e.cap hh hd' (by rw [back_length];omega) hn he.2.2.2 h₆
        (level_at hs.right h₄ C hc) (h₂.signs C hc)⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
