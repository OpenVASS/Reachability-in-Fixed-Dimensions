import Statements.RankPass
import Proofs.Upper.MixedPair.Prepare
import Proofs.Upper.MixedTree.Edit
import Proofs.Upper.Carry.Attach

/-! A change either clears a mark or replaces a single occurrence.
On internal calls, any new label must be at the last rank. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem Good.mono (h : Good top r b P e X j) (hx : X ≤ N) : Good top r b P e N j :=
  ⟨h.1.mono hx,h.2⟩

theorem last_child (hj : j.tier ≠ .original)
    (h : Pending.children (quota d e.cap) j.tier (u.items.map (Job.pending N)))
    (i : Job d) (hi : i ∈ u.items) : i.tier = .last := by
  have hm := List.mem_map_of_mem (f := Job.pending N) hi
  cases g : j.tier with
  | original => exact (hj g).elim
  | framed =>
    rw [g,Pending.children] at h
    exact h.2 _ hm
  | last =>
    rw [g,Pending.children] at h
    rw [h] at hm
    exact (List.not_mem_nil hm).elim

theorem change (hl : L ≤ X) (ht : t ≤ X) (he : e.Fits X)
    (hu : Tree.LiftAt Job.visit (Good top r b P e X) r X s u)
    (hs : (u.body Job.visit).size ≤ X) (hj : j ∈ u.items)
    (ho : top = false → j.tier ≠ .original)
    (hx : X ≤ N) (ev : Event r b P e X N j) :
    ∃ v < u.weight (fee e X), Live top r b t L P s e (N+N) v := by
  have hn : N ≤ N+N := Nat.le_add_right ..
  have hm := hx.trans hn
  rcases ev with ⟨_,low⟩ | ⟨p,hp,hr,hsize,hg,hc⟩
  · have hw := Tree.weight_lt (fun i _ => fee_le e i hx) hj (fee_lt e le_rfl hx low)
    have hf := Tree.weight_le (t := u) (fun i _ => fee_le e i hn)
    exact ⟨_,lt_of_le_of_lt hf hw,hl.trans hm,ht.trans hm,he.mono hm,u,
      ⟨hu.valid.mono hm,hu.first,hu.last,hu.project,fun i hi => (hu.good i hi).mono hm⟩,
      hs.trans hm,rfl⟩
  obtain ⟨v,hv⟩ := Tree.replace_at_rank hu.valid hx hj hp hr.first hr.last hr.project
  have hpay : p.weight (fee e N) < fee e N j := by
    rw [weight_eq]
    exact Pending.replace_lt (p := j.pending N) hc
  have hw : v.weight (fee e N) < u.weight (fee e N) := by
    have := hv.weight (fee e N)
    omega
  have h₁ := Tree.weight_le (t := v) (fun i _ => fee_le e i hn)
  have h₂ := Tree.weight_le (t := u) (fun i _ => fee_le e i hx)
  refine ⟨_,lt_of_le_of_lt h₁ (hw.trans_le h₂),hl.trans hm,ht.trans hm,he.mono hm,v,
    ⟨hv.valid.mono hn,hv.first.trans hu.first,hv.last.trans hu.last,?_,?_⟩,
    hv.size.trans (Nat.add_le_add (hs.trans hx) hsize),rfl⟩
  · exact fun x y m h => hu.project x y m (hv.project x y m h)
  intro i hi
  rcases hv.mem i hi with old | new
  · exact (hu.good i old).mono hm
  refine ⟨(hg i new).mono hn,fun e' => ?_⟩
  have hh := last_child (ho e') hc i new
  simp [hh]

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
