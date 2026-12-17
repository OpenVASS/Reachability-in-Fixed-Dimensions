import Statements.MixedRank
import Proofs.Upper.MixedTree.Weight
import Proofs.Upper.OuterLayer.Four
import Proofs.Upper.RankStep.Change

/-! Replace exactly one occurrence, preserving the order on both sides.
The same edit satisfies the weight equation for every choice of weights. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

variable {M : ℕ} {a : α} {p : Tree d α}

theorem ReadyAt.mono (ht : t.ReadyAt F r L) (hl : L ≤ M) : t.ReadyAt F r M := by
  induction t with
  | low => exact ⟨ht.1.mono hl,ht.2⟩
  | high => exact True.intro
  | join _ _ ih jh => exact ⟨ht.1,ih ht.2.1,jh ht.2.2⟩

theorem replace_exact_at (ht : t.ReadyAt F r L) (hl : L ≤ M) (ha : a ∈ t.items)
    (hp : p.ReadyAt F r M) (hf : (p.body F).first = (F a).start.stock)
    (hz : (p.body F).last = (F a).finish.stock)
    (he : ∀ x y k, (p.body F).Exec x y k → Connects (F a) x y k) :
    ∃ t' : Tree d α, t'.ReadyAt F r M ∧
      (t'.body F).size + 1 = (t.body F).size + (p.body F).size ∧
      (t'.body F).first = (t.body F).first ∧ (t'.body F).last = (t.body F).last ∧
      (∀ x y k, (t'.body F).Exec x y k → (t.body F).Exec x y k) ∧
      ∃ bs cs, t.items = bs ++ a :: cs ∧ t'.items = bs ++ p.items ++ cs := by
  induction t with
  | low => exact False.elim (List.not_mem_nil ha)
  | high b =>
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨p,hp,Nat.add_comm _ 1,hf,hz,he,[],[],rfl,(List.append_nil _).symm⟩
  | join v w ih jh =>
    rw [items] at ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨v',hv,hs,hf',hz',pe,bs,cs,eo,en⟩ := ih ht.2.1 h
      refine ⟨v'.join w,⟨hz'.trans ht.1,hv,ht.2.2.mono hl⟩,?_,hf',rfl,?_,
        bs,cs ++ w.items,?_,?_⟩
      · rw [body,body,Chain.size,Chain.size]
        omega
      · rintro x y k ⟨z,i,j,hi,hj,hij⟩
        exact ⟨z,i,j,pe _ _ _ hi,hj,hij⟩
      · simp [items,eo]
      · simp [items,en]
    · obtain ⟨w',hw,hs,hf',hz',pe,bs,cs,eo,en⟩ := jh ht.2.2 h
      refine ⟨v.join w',⟨ht.1.trans hf'.symm,ht.2.1.mono hl,hw⟩,?_,rfl,hz',?_,
        v.items ++ bs,cs,?_,?_⟩
      · rw [body,body,Chain.size,Chain.size]
        omega
      · rintro x y k ⟨z,i,j,hi,hj,hij⟩
        exact ⟨z,i,j,hi,pe _ _ _ hj,hij⟩
      · simp [items,eo]
      · simp [items,en]

theorem replace_at_rank {u : Tree d α} (ht : t.ReadyAt F r L) (hl : L ≤ M) (ha : a ∈ t.items)
    (hu : u.ReadyAt F r M) (hf : (u.body F).first = (F a).start.stock)
    (hz : (u.body F).last = (F a).finish.stock)
    (he : ∀ x y k, (u.body F).Exec x y k → Connects (F a) x y k) :
    ∃ t', EditAt F r t a u M t' := by
  obtain ⟨t',hv,hs,ef,ez,pe,bs,cs,eo,en⟩ := replace_exact_at ht hl ha hu hf hz he
  refine ⟨t',hv,by omega,ef,ez,pe,?_,?_⟩
  · intro x hx
    simp only [en,List.mem_append] at hx
    simp only [eo,List.mem_append,List.mem_cons]
    tauto
  · intro w
    simp only [weight,eo,en,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega

theorem Valid.mono (ht : t.Valid F L) (hl : L ≤ M) : t.Valid F M := by
  exact ready_four.mp ((ready_four.mpr ht).mono hl)

theorem replace_exact (ht : t.Valid F L) (hl : L ≤ M) (ha : a ∈ t.items)
    (hp : p.Valid F M) (hf : (p.body F).first = (F a).start.stock)
    (hz : (p.body F).last = (F a).finish.stock)
    (he : ∀ x y k, (p.body F).Exec x y k → Connects (F a) x y k) :
    ∃ t' : Tree d α, t'.Valid F M ∧
      (t'.body F).size + 1 = (t.body F).size + (p.body F).size ∧
      (t'.body F).first = (t.body F).first ∧ (t'.body F).last = (t.body F).last ∧
      (∀ x y k, (t'.body F).Exec x y k → (t.body F).Exec x y k) ∧
      ∃ bs cs, t.items = bs ++ a :: cs ∧ t'.items = bs ++ p.items ++ cs := by
  obtain ⟨t',hv,h⟩ := replace_exact_at (ready_four.mpr ht) hl ha (ready_four.mpr hp) hf hz he
  exact ⟨t',ready_four.mp hv,h⟩

theorem replace {u : Tree d α} (ht : t.Valid F L) (hl : L ≤ M) (ha : a ∈ t.items)
    (hu : u.Valid F M) (hf : (u.body F).first = (F a).start.stock)
    (hz : (u.body F).last = (F a).finish.stock)
    (he : ∀ x y k, (u.body F).Exec x y k → Connects (F a) x y k) :
    ∃ t', Edit F t a u M t' := by
  obtain ⟨t',h⟩ := replace_at_rank (ready_four.mpr ht) hl ha (ready_four.mpr hu) hf hz he
  exact ⟨t',ready_four.mp h.valid,h.size,h.first,h.last,h.project,h.mem,h.weight⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
