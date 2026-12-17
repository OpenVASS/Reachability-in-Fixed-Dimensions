import Proofs.Upper.RankSchedule.Offer
import Proofs.Upper.TerminalPlan.Theorem
import Proofs.Upper.Axes.Budget

/-! One application of the terminal plan suffices for all original
visits, with no search for a suitable subset of their marks. -/

namespace VASS.Ordinary.Raw.Terminal.Head

open Linear Bounds

noncomputable section

variable {d L s K V h : ℕ} {I : Type} [Fintype I] {F : I → Journey d}

theorem cost_bound (a b t : ℕ) : ∃ c, ∀ L,
    let s := elementary a L
    cost b L s (elementary t s) ≤ elementary c L := by
  have h := elementary_start (id : ℕ → ℕ)
  have hs := h.elementary a
  have hk := hs.elementary t
  have hw := ((Within.const 2).mul hs).add (.const 1)
  have hi := (h.add (h.mul h)).add (.const 1)
  have hp := (hs.add ((hk.add (.const 1)).mul hs)).add (hk.add hk)
  exact (hk.add (h.mul hw)).add ((hi.add hp).elementary b)

theorem Changed.mono {Z : Journey d} (h : Changed Z L K) (hv : K ≤ V) : Changed Z L V := by
  rcases h with ⟨t,ht,hp,hz,hl⟩ | hi
  · exact .inl ⟨t,ht.mono hv,hp,hz,
      hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _)⟩
  exact .inr (hi.mono hv)

omit [Fintype I] in
theorem listed_enlarge {t : Chain d} (h : Listed F L t) (hs : L ≤ s) : Listed F s t := by
  induction t with
  | visit => exact h
  | bridge => exact fun i => (h i).trans hs
  | join _ _ a b => exact ⟨h.1,a h.2.1,b h.2.2⟩

def noSites (d : ℕ) : Empty → Site d := Empty.elim

variable {A : Series d h} {n : Fin h → ℕ} {Z : (i : Fin h) → Panel d 1 (n i)}

def assemble (A : Series d h) (n : Fin h → ℕ) (Z : (i : Fin h) → Panel d 1 (n i)) :
    Lineup d h := ⟨A.gap,fun _ => 1,n,Z⟩

theorem assemble_eq (ho : ∀ i, Offer (A.slot i) L s K V (Z i)) :
    (assemble A n Z).chain = A.chain := by
  have he : (fun i => (Z i).old) = A.slot := funext fun i => (ho i).first.old
  exact congrArg (Lineup.interleave h A.gap) he

theorem proposal (hv : A.Valid F L) (ho : ∀ i, Offer (A.slot i) L s K V (Z i))
    (hs : L ≤ s) (H S : ℕ) : (assemble A n Z).Proposed F (noSites d) s H S := by
  refine ⟨hv.count.trans hs,fun j => (hv.lengths j).trans hs,
    hv.first.mono hs,hv.last.mono hs,fun j => listed_enlarge (hv.low j) hs,
    fun i => (ho i).first.proposed _ _ _ _ le_rfl,?_,?_⟩
  · intro i
    change (A.gap i.castSucc).last = (Z i).old.start.stock
    rw [(ho i).first.old,hv.left]
  · intro i
    change (A.gap i.succ).first = (Z i).old.finish.stock
    rw [(ho i).first.old,hv.right]

theorem joint_progress : JointProgress := by
  obtain ⟨a,b,hb⟩ := offers
  obtain ⟨t,ht⟩ := terminal_plan
  obtain ⟨c,hc⟩ := cost_bound a b t
  refine ⟨c,?_⟩
  intro d h I _ A F L hv
  let s := elementary a L
  let K := elementary t s
  let V := cost b L s K
  have hs : L ≤ s := (Nat.le_add_right ..).trans (elementary_ge _ _)
  have hV : V ≤ elementary c L := hc L
  have hK : K ≤ V := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  by_cases he : ∃ i, Changed (A.slot i) L V
  · obtain ⟨i,hi⟩ := he
    exact .inr ⟨i,hi.mono hV⟩
  have alt (i : Fin h) : ∃ r, ∃ Z : Panel d 1 r, Offer (A.slot i) L s K V Z :=
    (hb (A.slot i) L K hv.dim (hv.high i).1 (hv.high i).2).resolve_left
      (fun hi => he ⟨i,hi⟩)
  choose n Z ho using alt
  obtain ⟨H,_,S,_,_,plan⟩ := ht F (noSites d) s (hv.pos.trans_le hs) (hv.dim.trans hs)
    (hv.catalogue.trans hs) (by simp) (fun i => ⟨(hv.ready i).1.mono hs,(hv.ready i).2⟩)
    (fun i => Empty.elim i)
  rcases plan (assemble A n Z) (fun i => History.one (A.slot i)) (fun _ => 0)
      (proposal hv ho hs H S) (fun i => (ho i).first.actual s le_rfl) with
    done | ⟨i,b,j,hj,hl⟩ | ⟨i,M,R,m,f,hr,hm,_,hp,_,hw⟩
  · rw [assemble_eq ho] at done
    exact .inl (Chain.Exec.weaken done (hK.trans hV))
  · exact ((ho i).large_at b j hj |>.not_ge hl).elim
  · have hi := (ho i).charge M R m f hr hm hp
      (fun u hu => by simpa only [Nat.add_zero,Nat.mul_one] using hw u hu)
    exact .inr ⟨i,.inr (hi.mono hV)⟩

end
end VASS.Ordinary.Raw.Terminal.Head
