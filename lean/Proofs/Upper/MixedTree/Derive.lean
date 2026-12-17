import Proofs.Upper.MixedTree.Collect
import Proofs.Upper.MixedTree.Project

/-! Prepend an arbitrary marked tree to an existing series. At a join,
process the right subtree first, then prepend the left subtree. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

theorem prepend_at (ht : t.ReadyAt F r L) (hl : L ≤ K) (hb : Covers B t.gapVisits)
    (ha : Layout A B K m) (he : (t.body F).last = (A.gap 0).first) :
    ∃ l, ∃ D : Head.Series d l, Layout D B K ((t.body F).size + m) ∧
      List.ofFn D.slot = t.items.map F ++ List.ofFn A.slot ∧
      (D.gap 0).first = (t.body F).first ∧
      (D.gap (Fin.last l)).last = (A.gap (Fin.last h)).last ∧
      ∀ x y k, D.chain.Exec x y k → ((t.body F).join A.chain).Exec x y k := by
  induction t generalizing h m with
  | low s =>
    refine ⟨h,putLow s A,ha.putLow_ok (chain_listed ht.1 hl hb) he,?_,
      putLow_first s A,putLow_last s A,fun _ _ _ h => putLow_exec h⟩
    rfl
  | high a =>
    refine ⟨h+1,putHigh (F a) A,ha.putHigh_ok (F a) he,?_,
      putHigh_first _ _,putHigh_last _ _,fun _ _ _ h => putHigh_exec (F a) h⟩
    exact putHigh_slots (F a) A
  | join s t ih jh =>
    rw [gapVisits] at hb
    obtain ⟨m',C,hc,ec,fc,lc,pc⟩ :=
      jh ht.2.2 (fun W hw => hb W (List.mem_append_right _ hw)) ha he
    obtain ⟨l,D,hd,ed,fd,ld,pd⟩ :=
      ih ht.2.1 (fun W hw => hb W (List.mem_append_left _ hw)) hc (ht.1.trans fc.symm)
    refine ⟨l,D,?_,?_,fd,ld.trans lc,?_⟩
    · rw [body,Chain.size,Nat.add_assoc]
      exact hd
    · rw [ed,ec,items,List.map_append,List.append_assoc]
    · intro x y k hx
      obtain ⟨z,i,j,hi,hj,hij⟩ := pd x y k hx
      exact left_assoc (s := s.body F) (u := t.body F) (v := A.chain)
        ⟨z,i,j,hi,pc z y j hj,hij⟩

theorem prepend (ht : t.Valid F L) (hl : L ≤ K) (hb : Covers B t.gapVisits)
    (ha : Layout A B K m) (he : (t.body F).last = (A.gap 0).first) :
    ∃ l, ∃ D : Head.Series d l, Layout D B K ((t.body F).size + m) ∧
      List.ofFn D.slot = t.items.map F ++ List.ofFn A.slot ∧
      (D.gap 0).first = (t.body F).first ∧
      (D.gap (Fin.last l)).last = (A.gap (Fin.last h)).last ∧
      ∀ x y k, D.chain.Exec x y k → ((t.body F).join A.chain).Exec x y k := by
  exact prepend_at (ready_four.mpr ht) hl hb ha he

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
