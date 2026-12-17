import Proofs.Upper.VisitReadings.Recorded
import Statements.ReadingRules

/-! Absence of a mark concerns the actual opening of every visit. A face with lower rank omits at least one coordinate. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {K : Space d} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}

theorem Recorded.plain (hr : Recorded x w)
    (h : Only (View.faces K T β) ∅ w) : NoFace K T β x (w.map View.item) := by
  classical
  intro us V vs he S hl
  obtain ⟨u,v,rfl,rfl,hv⟩ := List.map_eq_append_iff.mp he
  cases v with
  | nil => simp at hv
  | cons W t =>
    have hw : W ∈ u++W::t := by simp
    have hf : S ∈ View.faces K T β W := by
      unfold View.faces
      rw [hr u W t rfl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
    exact Finset.notMem_empty _ (h _ hw hf)

theorem face_size (h : LowFace K T S x β) : S.card < d := by
  have hne : S ≠ T := by
    intro he
    subst S
    have := h.rank
    omega
  have hi := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.subset,hne⟩)
  exact hi.trans_le (by simpa using Finset.card_le_univ T)

def RecordData (Y : Stock d → List (Visit d P) → Prop) (x : Stock d)
    (w : List (View d P)) :=
  Recorded x w ∧ Y x (w.map View.item)

theorem ReadingRules.split_data {Y : Stock d → List (Visit d P) → Prop}
    (rule : ReadingRules G C K T β s Y μ R p q k e)
    (h : RecordData Y x (u++v)) :
    RecordData Y x u ∧ RecordData Y (x+(moves (u.map View.item)).sum) v := by
  obtain ⟨hr,hy⟩ := h
  rw [List.map_append] at hy
  obtain ⟨hu,hv⟩ := rule.split _ _ _ hy
  exact ⟨⟨hr.split.1,hu⟩,hr.split.2,hv⟩

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
