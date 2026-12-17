import Statements.OuterDescent
import Proofs.Upper.RankStep.Change

/-! Restore the last layer after separate local drops. Low branches
survive unchanged. Each labelled occurrence contributes its own cost. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

variable {l q : ℕ}

theorem restore_items (hr : u.ReadyAt Last.visit r K) (hk : K ≤ M)
    (hl : ∀ z ∈ u.items, OrdinaryPart z.visit.graph z.visit.start z.visit.finish r M l) :
    ∃ s : Chain d, Chain.Ready M s ∧ Chain.above r s = 0 ∧
      s.first = (u.body Last.visit).first ∧ s.last = (u.body Last.visit).last ∧
      (∀ i, Chain.above i (u.body Last.visit) = 0 → Chain.above i s = 0) ∧
      (∀ x y k, s.Exec x y k → (u.body Last.visit).Exec x y k) ∧
      s.size ≤ (u.body Last.visit).size + u.items.length*(l*(2*M+1)) := by
  induction u with
  | low s =>
    exact ⟨s,hr.1.mono hk,hr.2,rfl,rfl,fun _ h => h,fun _ _ _ h => h,Nat.le_add_right ..⟩
  | high z =>
    obtain ⟨s,hs,hp,hz,hm⟩ := hl z List.mem_cons_self
    refine ⟨s,hs,hz,hp.first,hp.last,?_,hp.project,?_⟩
    · intro i hi
      rw [Tree.body,Chain.above] at hi
      apply hp.rank
      split at hi <;> omega
    · simpa only [Tree.items,List.length_cons,List.length_nil,zero_add,one_mul] using
        hm.trans (Nat.le_add_left _ (Tree.body Last.visit (.high z)).size)
  | join u v ih jh =>
    rw [Tree.items] at hl
    obtain ⟨s,hs,sz,fs,ls,rs,ps,ms⟩ := ih hr.2.1 (fun z hz => hl z (List.mem_append_left _ hz))
    obtain ⟨t,ht,tz,ft,lt,rt,pt,mt⟩ := jh hr.2.2 (fun z hz => hl z (List.mem_append_right _ hz))
    refine ⟨s.join t,⟨ls.trans (hr.1.trans ft.symm),hs,ht⟩,?_,fs,lt,?_,?_,?_⟩
    · rw [Chain.above,sz,tz]
    · intro i hi
      rw [Tree.body,Chain.above] at hi
      rw [Chain.above,rs i (by omega),rt i (by omega)]
    · rintro a b k ⟨z,i,j,hg,hh,he⟩
      exact ⟨z,i,j,ps _ _ _ hg,pt _ _ _ hh,he⟩
    · rw [Tree.body,Chain.size,Chain.size,Tree.items,List.length_append,Nat.add_mul]
      omega

theorem restore_layer : RestoreLayer := by
  intro d r P K M n h q l G x y u hu hk hl
  obtain ⟨s,hs,hz,hf,he,ha,hp,hn⟩ := restore_items hu.ready hk hl
  have hr := hu.represents
  refine ⟨s,hs,⟨hf.trans hr.first,he.trans hr.last,fun i hi => ha i (hr.rank i hi),
    fun a b k e => hr.project _ _ _ (hp a b k e)⟩,hz,hn.trans ?_⟩
  rw [Nat.add_mul,Nat.mul_assoc h l]
  exact Nat.add_le_add (hu.leaves.trans (Nat.mul_le_mul_left n (by omega)))
    (Nat.mul_le_mul_right _ hu.count)

end VASS.Ordinary.Raw.Terminal.Outer
