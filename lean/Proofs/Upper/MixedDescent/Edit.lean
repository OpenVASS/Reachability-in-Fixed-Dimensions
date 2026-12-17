import Proofs.Upper.MixedDescent.Children

/-! Change just one occurrence in a marked chain. The input chain
and its original good execution are kept throughout the argument. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget

variable {d L X N b : ℕ} {s : Chain d} {t : Tree d (Job d)} {j : Job d} {e : Entry}

def room (N : ℕ) := N + (2*N+1)*N

theorem Entry.Fits.mono (h : e.Fits L) (hl : L ≤ N) : e.Fits N :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hl⟩

theorem spend (he : e.Fits L)
    (ht : Tree.Lift Job.visit (fun j => j.Valid e b L) L s t)
    (hs : (t.body Job.visit).size ≤ L) (hj : j ∈ t.items)
    (hl : L ≤ N) (hc : Children j e b N) :
    ∃ v < t.weight (fee e L), State s e b (room N) v := by
  obtain ⟨u,hu,hu',hpay⟩ := hc
  obtain ⟨r,hr⟩ := Tree.replace ht.valid hl hj hu.valid hu.first hu.last hu.project
  have hn : N ≤ room N := Nat.le_add_right ..
  have hw : u.weight (fee e N) < fee e N j := by
    rw [weight_eq]
    exact Pending.replace_lt (p := j.pending N) hpay
  have hw' : r.weight (fee e N) < t.weight (fee e N) := by
    have := hr.weight (fee e N)
    omega
  have h₁ := Tree.weight_le (t := t) (fun j _ => fee_le e j hl)
  have h₂ := Tree.weight_le (t := r) (fun j _ => fee_le e j hn)
  refine ⟨_,lt_of_le_of_lt h₂ (hw'.trans_le h₁),he.mono (hl.trans hn),r,
    ⟨hr.valid.mono hn,hr.first.trans ht.first,hr.last.trans ht.last,?_,?_⟩,
    hr.size.trans (Nat.add_le_add (hs.trans hl) hu'),rfl⟩
  · exact fun x y k h => ht.project x y k (hr.project x y k h)
  intro a ha
  rcases hr.mem a ha with old | new
  · exact (ht.good a old).mono (hl.trans hn)
  exact (hu.good a new).mono hn

theorem update (hd : d = 6) (he : e.Fits L)
    (ht : Tree.Lift Job.visit (fun j => j.Valid e b L) L s t)
    (hs : (t.body Job.visit).size ≤ L) (hj : j ∈ t.items)
    (hl : L ≤ X) (hn : X ≤ N) (hp : 0 < N) (change : j.Event e X N) :
    ∃ v < t.weight (fee e L), State s e b (room N) v := by
  have h := hl.trans hn
  have hr : N ≤ room N := Nat.le_add_right ..
  rcases change with ⟨_,low⟩ | ⟨ho,hc⟩ | ⟨ho,hc⟩ | ⟨ho,hc⟩
  · have hm := h.trans hr
    have hw := Tree.weight_lt (fun a _ => fee_le e a h) hj (fee_lt e hl hn low)
    have hf := Tree.weight_le (t := t) (fun a _ => fee_le e a hr)
    exact ⟨_,lt_of_le_of_lt hf hw,he.mono hm,t,
      ⟨ht.valid.mono hm,ht.first,ht.last,ht.project,fun a ha => (ht.good a ha).mono hm⟩,
      hs.trans hm,rfl⟩
  · exact spend he ht hs hj h (original_children b hd (he.mono h) ho hp hc)
  · exact spend he ht hs hj h (middle_children b ho hc)
  exact spend he ht hs hj h (last_children b e ho hc)

end VASS.Ordinary.Raw.Terminal.Mixed
