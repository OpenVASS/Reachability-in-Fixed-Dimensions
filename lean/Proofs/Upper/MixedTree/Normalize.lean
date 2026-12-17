import Proofs.Upper.MixedTree.Derive

/-! Choose the final bridge at the last stock and project every execution
of the resulting series, including ones with different exterior stocks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

theorem covers_self (ws : List (Journey d)) : Covers ws.get ws := by
  intro W hw
  exact List.mem_iff_get.mp hw

theorem ordered {D : Head.Series d t.items.length} (e : List.ofFn D.slot = t.items.map F)
    (i : Fin t.items.length) : D.slot i = F (t.items.get i) := by
  have hs := congrArg (fun w => w[i.val]?) e
  simpa [List.getElem?_eq_getElem,i.isLt,List.get_eq_getElem] using hs

theorem normalize_at (ht : t.ReadyAt F r L) (hl : L ≤ K) :
    ∃ D : Head.Series d t.items.length,
      Layout D t.gapVisits.get K ((t.body F).size + 1) ∧
      (∀ i, D.slot i = F (t.items.get i)) ∧
      (D.gap 0).first = (t.body F).first ∧
      (D.gap (Fin.last t.items.length)).last = (t.body F).last ∧
      ∀ x y k, D.chain.Exec x y k → (t.body F).Exec x y k := by
  obtain ⟨l,D,hd,ed,fd,ld,pd⟩ :=
    prepend_at ht hl (covers_self _) (stop_layout (t.body F).last) rfl
  have e : List.ofFn D.slot = t.items.map F := by simpa using ed
  have se : l = t.items.length := by simpa using congrArg List.length e
  subst l
  refine ⟨D,hd,ordered e,fd,ld,?_⟩
  intro x y k hx
  exact strip_right (z := (t.body F).last) (pd x y k hx)

theorem normalize (ht : t.Valid F L) (hl : L ≤ K) :
    ∃ D : Head.Series d t.items.length,
      Layout D t.gapVisits.get K ((t.body F).size + 1) ∧
      (∀ i, D.slot i = F (t.items.get i)) ∧
      (D.gap 0).first = (t.body F).first ∧
      (D.gap (Fin.last t.items.length)).last = (t.body F).last ∧
      ∀ x y k, D.chain.Exec x y k → (t.body F).Exec x y k := by
  exact normalize_at (ready_four.mpr ht) hl

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
