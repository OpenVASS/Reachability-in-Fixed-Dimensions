import Statements.MixedTree

/-! Insert a low chain into the first gap or a marked visit with an identity
bridge. The rightmost gap keeps its last stock. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

structure Layout (A : Head.Series d h) (B : Fin n → Journey d) (K m : ℕ) : Prop where
  lengths : ∀ j, (A.gap j).size ≤ m
  low : ∀ j, Listed B K (A.gap j)
  left : ∀ i, (A.gap i.castSucc).last = (A.slot i).start.stock
  right : ∀ i, (A.gap i.succ).first = (A.slot i).finish.stock

def idle (x : Stocking d) : Chain d := .bridge x x

def stop (x : Stocking d) : Head.Series d 0 := ⟨fun _ => idle x,Fin.elim0⟩

def putLow (s : Chain d) (A : Head.Series d h) : Head.Series d h :=
  ⟨Fin.cons (s.join (A.gap 0)) (A.gap ∘ Fin.succ),A.slot⟩

def putHigh (W : Journey d) (A : Head.Series d h) : Head.Series d (h+1) :=
  ⟨Fin.cons (idle W.start.stock) A.gap,Fin.cons W A.slot⟩

theorem idle_listed (x : Stocking d) : Listed B K (idle x) := by
  intro i
  simp

theorem stop_layout (x : Stocking d) : Layout (stop x) B K 1 :=
  ⟨fun _ => le_rfl,fun _ => idle_listed _,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem putLow_first (s : Chain d) (A : Head.Series d h) :
    ((putLow s A).gap 0).first = s.first := by
  simp [putLow,Chain.first]

theorem putLow_last (s : Chain d) (A : Head.Series d h) :
    ((putLow s A).gap (Fin.last h)).last = (A.gap (Fin.last h)).last := by
  cases h with
  | zero => rfl
  | succ h =>
    rw [show Fin.last (h+1) = (Fin.last h).succ from rfl]
    simp [putLow]

theorem Layout.putLow_ok (ha : Layout A B K m) (hs : Listed B K s)
    (he : s.last = (A.gap 0).first) : Layout (putLow s A) B K (s.size + m) := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => simpa [putLow,Chain.size] using Nat.add_le_add_left (ha.lengths 0) s.size
    | succ i =>
      simpa [putLow] using (ha.lengths i.succ).trans (Nat.le_add_left m s.size)
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨he,hs,ha.low 0⟩
    | succ i => simpa [putLow] using ha.low i.succ
  · intro i
    cases h with
    | zero => exact Fin.elim0 i
    | succ h =>
      cases i using Fin.cases with
      | zero => exact ha.left 0
      | succ j =>
        rw [show j.succ.castSucc = j.castSucc.succ from rfl]
        simpa [putLow] using ha.left j.succ
  · intro i
    simpa [putLow] using ha.right i

theorem putHigh_first (W : Journey d) (A : Head.Series d h) :
    ((putHigh W A).gap 0).first = W.start.stock := rfl

theorem putHigh_last (W : Journey d) (A : Head.Series d h) :
    ((putHigh W A).gap (Fin.last (h+1))).last = (A.gap (Fin.last h)).last := by
  rw [show Fin.last (h+1) = (Fin.last h).succ from rfl]
  simp [putHigh]

theorem putHigh_slots (W : Journey d) (A : Head.Series d h) :
    List.ofFn (putHigh W A).slot = W :: List.ofFn A.slot := by
  simp [putHigh,List.ofFn_succ]

theorem Layout.putHigh_ok (ha : Layout A B K m) (W : Journey d)
    (he : W.finish.stock = (A.gap 0).first) : Layout (putHigh W A) B K (1 + m) := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => exact Nat.le_add_right 1 m
    | succ i => simpa [putHigh] using (ha.lengths i).trans (Nat.le_add_left m 1)
  · intro j
    cases j using Fin.cases with
    | zero => exact idle_listed _
    | succ i => simpa [putHigh] using ha.low i
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [show j.succ.castSucc = j.castSucc.succ from rfl]
      simpa [putHigh] using ha.left j
  · intro i
    cases i using Fin.cases with
    | zero => simpa [putHigh] using he.symm
    | succ j => simpa [putHigh] using ha.right j

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
