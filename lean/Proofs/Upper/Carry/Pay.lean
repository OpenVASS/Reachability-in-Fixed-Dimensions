import Proofs.Upper.Carry.Input

/-! An inherited occurrence is never selected for replacement.
No such occurrence can be created by either lower rank. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Carry

open Budget

variable {d L K N : ℕ} {α : Type} {F : α → Journey d} {t : Tree d α}
  {u : Tree d (Job d)} {j : Job d}

theorem child_not_original {p : Tree d (Job d)} {B : ℕ}
    (hn : j.tier ≠ .original) (h : Pending.children B j.tier (p.items.map (Job.pending N)))
    (a : Job d) (ha : a ∈ p.items) : a.tier ≠ .original := by
  have hm := List.mem_map_of_mem (f := Job.pending N) ha
  cases e : j.tier with
  | original => exact (hn e).elim
  | last =>
    rw [e,Pending.children] at h
    rw [h] at hm
    exact False.elim (List.not_mem_nil hm)
  | framed =>
    rw [e,Pending.children] at h
    have ht : a.tier = .last := h.2 _ hm
    simp [ht]

theorem update (hl : L ≤ K)
    (hu : Tree.Lift Job.visit (Good (fun Z => ∃ i ∈ t.items, F i = Z) L K)
      K (t.body F) u) (hs : (u.body Job.visit).size ≤ K)
    (hj : j ∈ u.items) (ht : j.tier ≠ .original)
    (hk : K ≤ N) (ch : j.Event (entry L) K N) :
    ∃ v < u.weight (fee (entry L) K), Live F t L (room N) v := by
  let e := entry L
  have hr : N ≤ room N := Nat.le_add_right ..
  have hm := hk.trans hr
  have help (h : Children j e 0 N) :
      ∃ v < u.weight (fee e K), Live F t L (room N) v := by
    obtain ⟨p,hp,hsz,paid⟩ := h
    obtain ⟨r,h⟩ := Tree.replace hu.valid hk hj hp.valid hp.first hp.last hp.project
    have cost : p.weight (fee e N) < fee e N j := by
      rw [weight_eq]
      exact Pending.replace_lt (p := j.pending N) paid
    have drop : r.weight (fee e N) < u.weight (fee e N) := by
      have := h.weight (fee e N)
      omega
    have h₁ := Tree.weight_le (t := r) (fun a _ => fee_le e a hr)
    have h₂ := Tree.weight_le (t := u) (fun a _ => fee_le e a hk)
    refine ⟨_,lt_of_le_of_lt h₁ (drop.trans_le h₂),hl.trans hm,r,
      ⟨h.valid.mono hr,h.first.trans hu.first,h.last.trans hu.last,?_,?_⟩,
      h.size.trans (Nat.add_le_add (hs.trans hk) hsz),rfl⟩
    · exact fun x y k hr' => hu.project x y k (h.project x y k hr')
    intro a ha
    rcases h.mem a ha with old | new
    · exact (hu.good a old).mono hm
    exact ⟨fun ho => (child_not_original ht paid a new ho).elim,
      fun _ => (hp.good a new).mono hr⟩
  rcases ch with ⟨_,low⟩ | ⟨ho,_⟩ | ⟨ho,hc⟩ | ⟨ho,hc⟩
  · have hw := Tree.weight_lt (fun a _ => fee_le e a hk) hj (fee_lt e le_rfl hk low)
    have hf := Tree.weight_le (t := u) (fun a _ => fee_le e a hr)
    exact ⟨_,lt_of_le_of_lt hf hw,hl.trans hm,u,
      ⟨hu.valid.mono hm,hu.first,hu.last,hu.project,fun a ha => (hu.good a ha).mono hm⟩,
      hs.trans hm,rfl⟩
  · exact (ht ho).elim
  · exact help (middle_children 0 ho hc)
  exact help (last_children 0 e ho hc)

end VASS.Ordinary.Raw.Terminal.Mixed.Carry
