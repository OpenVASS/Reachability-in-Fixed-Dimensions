import Proofs.Upper.Reversible.Plain
import Proofs.Upper.Reversible.Prepare
import Proofs.Upper.Reversible.Budget

namespace VASS.Ordinary.Raw

open Reversible

variable {d L B Q : ℕ} {J K : Journey d} {G : List (Arc d)}

theorem ShallowAt.mono (h : ShallowAt J B) (hb : B ≤ Q) : ShallowAt J Q := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,hi,fun _ _ _ e g => (he _ _ _ e g).trans hb⟩

theorem price_free_rule : PriceFreeRule := by
  obtain ⟨a,ha⟩ := schedule
  obtain ⟨c,hc⟩ := Reversible.budget a
  refine ⟨c,?_⟩
  intro d J L hd hl hv hs hw hf hp B
  let k := elementary a L
  let b := safety k
  have hk : k ≤ b := Nat.le_add_right ..
  obtain ⟨hm,he,hb⟩ := hc L
  rcases ha J L hd hl hv hs hw hf b hk with hh|⟨s,hr,n,hn⟩
  · exact .inr (hh.mono hm)
  obtain ⟨r,h⟩ := neutral (k := k) s.catalogue hl hv hp (by rw [Fintype.card_fin];exact hr)
  exact .inl ⟨_,s.plain h hn le_rfl he hb⟩

theorem ready_paid (h : Chain.Ready L (.visit J)) : Paid J := by
  obtain ⟨_,_,hs,hw,he⟩ := h
  have hr := (links (x := J.start) (y := J.finish) (G := J.graph) hs).2.2
  intro i hi
  have hh : Silent J.graph i := hi
  exact ⟨floor_of_visit hw he hr hh,
    floor_of_visit hw.reverse (back_subset he) (across hr) hh.reverse⟩

theorem ready_served (h : Chain.Ready L (.visit J)) : Served L J :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ready_paid h⟩

end VASS.Ordinary.Raw
