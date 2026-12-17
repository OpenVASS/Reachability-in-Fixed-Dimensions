import Statements.OuterLayer
import Proofs.Upper.SpanCatalogue.Support

/-! Count occurrences with no prescribed level and recover their
basis from the catalogue chosen at entry. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

variable {q : ℕ} {D : ℕ → Finset (Space d)} {z : Last d}

theorem unknown_count (l : List (Last d)) :
    (l.filter fun z => !z.known).length = (l.map Last.unknown).sum := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    cases hz : z.known <;> simp [hz,Last.unknown,ih,Nat.add_comm]

theorem Layer.count_unknown (hu : Layer G x y r P K n h q u) :
    (u.items.filter fun z => !z.known).length ≤ q := by
  rw [unknown_count]
  exact hu.unknown

theorem Layer.catalogue (hu : Layer G x y r P K n h q u)
    (hc : SpanCatalogue d P C D) (hz : z ∈ u.items) (he : z.known = false) :
    LocalBound z.visit P ∧ SmallSpace (cycleSpace z.visit.graph) (P*P) ∧
      (∃ b, SpanLabel C z.visit.graph b) ∧ cycleSpace z.visit.graph ∈ D r := by
  obtain ⟨_,hr,h⟩ := hu.valid z hz
  have hl : LocalBound z.visit P := by simpa only [he,Bool.false_eq_true,if_false] using h
  obtain ⟨_,hs,hb,hd⟩ := hc.subgraph z.visit hl _ (List.Subset.refl _)
  exact ⟨hl,hs,hb,hr ▸ hd⟩

theorem Layer.framed (hu : Layer G x y r P K n h q u) (hz : z ∈ u.items)
    (he : z.known = true) : Framed z.visit (cycleSpace z.visit.graph) K := by
  simpa only [he,if_true] using (hu.valid z hz).2.2

end VASS.Ordinary.Raw.Terminal.Outer
