import Proofs.Upper.VisitReadings.Boundaries
import Proofs.Upper.MarkedBands.Theorem

/-! Transfer the repeated observations to the actual word. The marks control the stock at each of the four entrances. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {K : Space d} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}

theorem used_views (h : Uses View.char Ω w) :
    Uses Visit.letter Ω (w.map View.item) := by
  intro V hv
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hv
  exact h W hW

theorem full_views (h : Greedy.Full View.char Ω w) :
    Greedy.Full Visit.letter Ω (w.map View.item) := by
  intro i hi
  obtain ⟨W,hW,hv⟩ := h i hi
  exact ⟨_,List.mem_map_of_mem hW,hv⟩

theorem complete_views (h : Complete View.char Ω k w) :
    Complete Visit.letter Ω k (w.map View.item) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.map_append]
    exact .cons (full_views h) ih

theorem Recorded.support (hr : Recorded x (u++v++t++w))
    (h₀ : Begins (View.faces K T β) S (u++v++t++w))
    (h₁ : Begins (View.faces K T β) S v)
    (h₂ : Begins (View.faces K T β) S t)
    (h₃ : Begins (View.faces K T β) S w)
    (hu : Uses View.char Ω (u++v++t++w))
    (hd : Complete View.char Ω k v) (he : Greedy.Full View.char Ω t)
    (hv : Greedy.Full View.char Ω w)
    (hb : Band View.read s S J n (u++v++t++w) w) :
    SupportWord K T S β s k x (u.map View.item) (v.map View.item)
      (t.map View.item) (w.map View.item) := by
  have hne : u++v++t++w ≠ [] := by
    obtain ⟨_,_,hh,_⟩ := h₀
    rw [hh]
    simp
  refine ⟨Ω,n,J,hb.index,hb.subset,?_,complete_views hd,full_views he,full_views hv,
    hr.begins h₀,hr.split.1.split.1.split.2.begins h₁,?_,?_,?_,?_⟩
  · simpa only [List.map_append] using used_views hu
  · simpa only [List.map_append] using hr.split.1.split.2.begins h₂
  · simpa only [List.map_append] using hr.split.2.begins h₃
  · simpa only [List.map_append] using hr.ceiling hne hb.low
  simpa only [List.map_append] using hr.split.2.future hb.high

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
