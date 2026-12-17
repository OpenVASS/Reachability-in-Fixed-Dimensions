import Statements.WideHigher
import Proofs.Upper.RankDefect.Origins

/-! Read the additional hypotheses from the job before splitting the
two sides. The current size L already includes any earlier padding.
A long graph at the upper rank cannot use the short-graph alternative. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}
variable {B : ℕ}

theorem good_origins (he : e.Fits L) (hn : e.cap ≤ n) (ht : j.tier ≠ .original)
    (hj : Valid (2*r) a P e L j) :
    (∀ C, Origin j.visit.graph j.space j.active C n L r B →
      GoodOrigin j.visit.graph j.space j.active C n L r B) ∧
    (∀ C, Origin (back j.visit.graph) j.space j.active C n L r B →
      GoodOrigin (back j.visit.graph) j.space j.active C n L r B) := by
  unfold Valid at hj
  cases g : j.tier with
  | original => exact (ht g).elim
  | last =>
    simp only [g] at hj
    have hn : ¬2*r < dimension j.space := by rw [hj.2.2.1]; exact lt_irrefl _
    constructor <;> intro C hc <;>
      exact ⟨hc,fun h => (hn h).elim,fun _ h => (hn h).elim,fun _ h => (hn h).elim⟩
  | framed =>
    simp only [g] at hj
    obtain ⟨_,_,_,hl,hf⟩ := hj
    obtain ⟨h₁,h₂⟩ := letters hl
    have h : n < j.visit.graph.length →
        Framed j.visit j.space L ∧ Linear.Grouping.Positive j.space :=
      fun hlong => hf.resolve_left fun h => (not_le_of_gt hlong) (h.1.trans hn)
    have hb : n < (back j.visit.graph).length →
        Framed j.visit j.space L ∧ Linear.Grouping.Positive j.space :=
      fun hlong => h (by rwa [back_length] at hlong)
    exact ⟨fun C hc => ⟨hc,fun _ => ⟨e.cap,hn,he.2.2.2,h₁⟩,fun hl _ => (h hl).1.small,
      fun hl _ => (h hl).2⟩,
      fun C hc => ⟨hc,fun _ => ⟨e.cap,hn,he.2.2.2,h₂⟩,fun hl _ => (hb hl).1.small,
        fun hl _ => (hb hl).2⟩⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
