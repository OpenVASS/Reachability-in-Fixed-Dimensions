import Statements.OuterGroups
import Proofs.Upper.ThinStore.Middle
import Proofs.Upper.SplitVisit.Represent

/-! Join consecutive boxed visits across their actual bridges.
A bridge of length at most one has no intermediate stock. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

theorem append_box (hu : Run G x u y) (ha : Store.InBox G f B x u)
    (hb : Store.InBox G f B y v) : Store.InBox G f B x (u ++ v) := by
  intro a b z he hz
  rcases List.append_eq_append_iff.mp he with ⟨t,rfl,ht⟩|⟨t,ht,_⟩
  · exact hb _ _ _ ht (hz.cut_unique hu)
  · exact ha _ _ _ ht hz

theorem short_box (h : Run G x w y) (hl : w.length ≤ 1)
    (hx : (read f x.stock).natAbs ≤ B) (hy : (read f y.stock).natAbs ≤ B) :
    Store.InBox G f B x w := by
  rintro a b z rfl hz
  cases a with
  | nil =>
    cases hz
    exact hx
  | cons e t =>
    have hb : b = [] := List.length_eq_zero_iff.mp (by
      rw [List.length_append,List.length_cons] at hl
      omega)
    subst b
    rw [List.append_nil] at h
    rw [hz.unique h]
    exact hy

theorem box_on {D : List (Arc d)} (h : Run G x w y) (hb : Store.InBox G f B x w) :
    Store.InBox D f B x w := by
  intro a b z he hz
  have hs := h.subset
  rw [he] at hs
  exact hb a b z he (hz.restrict (fun _ ha => hs (List.mem_append_left _ ha)))

theorem piece (ht : T.Realizes G x w y H P) {a b : Fin l} (hab : a ≤ b)
    (hb : ∀ i : Fin l, a ≤ i → i ≤ b →
      Store.InBox (T.visit i).graph f B (T.visit i).start (T.visit i).word) :
    ∃ v, Run G (T.visit a).start v (T.visit b).finish ∧
      Store.InBox G f B (T.visit a).start v := by
  have one (i : Fin l) := (ht.run i).mono (ht.sub i)
  cases l with
  | zero => exact Fin.elim0 a
  | succ l =>
    induction b using Fin.induction with
    | zero =>
      have he : a = 0 := le_antisymm hab (Fin.zero_le _)
      subst a
      exact ⟨_,one 0,box_on (ht.run 0) (hb 0 le_rfl le_rfl)⟩
    | succ j ih =>
      by_cases he : a = j.succ
      · subst a
        exact ⟨_,one _,box_on (ht.run _) (hb _ le_rfl le_rfl)⟩
      have hstrict : a < j.succ := lt_of_le_of_ne hab he
      have hle : a ≤ j.castSucc := Nat.le_of_lt_succ hstrict
      obtain ⟨v,hv,hv'⟩ := ih hle (fun k hk hu => hb k hk (hu.trans (Nat.le_succ j.val)))
      have hc := ht.cross j.castSucc
      have hnext : T.point j.castSucc.succ = (T.visit j.succ).start := (ht.start j.succ).symm
      rw [hnext] at hc
      have hlast := hb j.succ hab le_rfl
      have hbridge := short_box hc (ht.short j.castSucc)
        (hv' _ [] _ (List.append_nil _).symm hv) hlast.start
      exact ⟨_,(hv.append hc).append (one _),append_box (hv.append hc)
        (append_box hv hv' hbridge) (box_on (ht.run _) hlast)⟩

theorem bridge (h : Run G x w y) (hl : w.length ≤ 1) (hu : BoundUpdates G K) :
    Ready H K (.bridge x.stock y.stock) ∧ (Chain.bridge x.stock y.stock).Represents G x y := by
  cases h with
  | nil => exact ⟨fun i => by simp,idle _ _⟩
  | @cons x y z a w ha hf hw =>
    have he : w = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hl; omega)
    subst w
    cases hw
    exact Chain.jump hf ha hu

end VASS.Ordinary.Raw.Terminal.Outer
