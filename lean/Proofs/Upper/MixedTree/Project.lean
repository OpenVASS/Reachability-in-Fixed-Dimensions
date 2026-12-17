import Proofs.Upper.MixedTree.Sequence
import Proofs.Upper.Joint.Model

/-! Each insertion projects at arbitrary stocks with the same length allowance. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

theorem series_first (A : Head.Series d h) : A.chain.first = (A.gap 0).first := by
  cases h <;> rfl

theorem series_last (A : Head.Series d h) :
    A.chain.last = (A.gap (Fin.last h)).last := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih ⟨A.gap ∘ Fin.succ,A.slot ∘ Fin.succ⟩

theorem right_assoc (he : ((s.join u).join v).Exec x y k) :
    (s.join (u.join v)).Exec x y k := by
  obtain ⟨a,m,l,⟨b,i,j,hi,hj,hij⟩,hl,hml⟩ := he
  exact ⟨b,i,j+l,hi,⟨a,j,l,hj,hl,le_rfl⟩,by omega⟩

theorem left_assoc (he : (s.join (u.join v)).Exec x y k) :
    ((s.join u).join v).Exec x y k := by
  obtain ⟨a,m,l,hm,⟨b,i,j,hi,hj,hij⟩,hml⟩ := he
  exact ⟨b,m+i,j,⟨a,m,i,hm,hi,le_rfl⟩,hj,by omega⟩

theorem idle_stock (he : (idle z).Exec x y k) : y = x := by
  funext i
  exact Int.ofNat_inj.mp (sub_eq_zero.mp ((he.2 i).trans (sub_self _)))

theorem strip_left (he : ((idle z).join s).Exec x y k) : s.Exec x y k := by
  obtain ⟨a,i,j,hi,hj,hij⟩ := he
  obtain rfl := idle_stock hi
  exact hj.weaken (by omega)

theorem strip_right (he : (s.join (idle z)).Exec x y k) : s.Exec x y k := by
  obtain ⟨a,i,j,hi,hj,hij⟩ := he
  obtain rfl := idle_stock hj
  exact hi.weaken (by omega)

theorem putHigh_exec (W : Journey d) (he : (putHigh W A).chain.Exec x y k) :
    ((Chain.visit W).join A.chain).Exec x y k := by
  have eq : (putHigh W A).chain =
      (idle W.start.stock).join ((Chain.visit W).join A.chain) := by
    simp [putHigh,Head.Series.chain,Lineup.interleave,Function.comp_def]
  rw [eq] at he
  exact strip_left he

theorem putLow_exec (he : (putLow s A).chain.Exec x y k) :
    (s.join A.chain).Exec x y k := by
  cases h with
  | zero => exact he
  | succ h =>
    simp only [putLow,Head.Series.chain,Lineup.interleave,Function.comp_def,
      Fin.cons_zero,Fin.cons_succ] at he ⊢
    exact right_assoc he

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
