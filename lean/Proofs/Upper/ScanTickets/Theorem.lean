import Proofs.Upper.ScanTickets.Cost
import Proofs.Upper.ScanForm.Theorem
import Proofs.Upper.PeakPart.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

variable {M c n L : ℕ} {A : Slice d} {k : Segment d} {g : Row d}
  {s : List (Slice d)} {t : List (Segment d)} {b : Row d}

namespace Slice

structure Fills (s : List (Slice d)) (t : List (Segment d)) (J : Finset (Fin d)) : Prop where
  length : t.length = s.length
  original : Segment.reference t = Slice.reference s
  sum : Segment.total t = Slice.total s
  tests : ∀ a E, Slice.Design J E a s → Segment.Design J E a t

theorem Fills.extend {B : A.Bookings} (hf : Fills s t J) (hv : A.Valid B G H M S Q T)
    (hd : 0 < D) : Fills (A::s) (segment B D g :: t) J := by
  let k := segment B D g
  have hs : Visits.project (k.stepSum k.part.stops) k.old = A.sumBefore A.part.stops :=
    funext fun i => old_steps hv hd (fun _ ht => ht) i
  refine ⟨by simp [hf.length],?_,?_,?_⟩
  · funext i
    exact congrArg (effect (bare A.part.script) i + ·) (congrFun hf.original i)
  · exact congrArg₂ (· + ·) hs hf.sum
  · intro a E h
    rw [Design] at h
    change Segment.Design J E a (k::t)
    rw [Segment.Design]
    constructor
    · intro i hi b c e
      have hb : b ⊆ A.part.stops := by
        change A.part.stops = b ++ c at e
        rw [e]
        exact List.subset_append_left _ _
      change -E ≤ a i + evaluate ((segment B D g).stepSum b i) (wage B D)
      rw [old_steps hv hd hb]
      exact h.1 _ hi _ _ e
    · have he : k.next a = A.next a := by
        funext i
        unfold Segment.next Slice.next
        rw [show evaluate (k.stepSum k.part.stops i) k.old = _ from congrFun hs i]
        rfl
      rw [he]
      exact hf.tests _ _ h.2

end Slice

theorem scan_tickets : ScanTickets := by
  obtain ⟨c,hc⟩ := peak_rule
  refine ⟨c,?_⟩
  intro d G J U V M P R W C S Q T D p q b s sc hv hu hd hD hm hw hb hℓ hk h
  have ht : ∃ t, Scan G J V (ticketSize M) W S Q T D p q U b t ∧ Slice.Fills s t J := by
    clear hℓ
    induction h with
    | nil => exact ⟨[],.nil,rfl,rfl,rfl,fun _ _ _ => trivial⟩
    | @cons A s q b H ha he _ ih =>
      obtain ⟨t,ht,hf⟩ := ih
      obtain ⟨B,hvB⟩ := Slice.select ha
      obtain ⟨l,z,X,hn,hp,hh⟩ := ha.peak
      obtain ⟨g,hg⟩ := hc G A.part l z S X H P R W T Q sc hn hp hh
      exact ⟨Slice.segment B D g :: t,
        .cons (Slice.valid ha hvB hd hm hv hg) he ht,hf.extend hvB hD⟩
  obtain ⟨t,ht,hf⟩ := ht
  have hℓ' := hf.length.le.trans (hℓ.trans (Slice.within M))
  obtain ⟨B,hB⟩ := scan_form G J U V (ticketSize M) W C S Q T D p q b t hu
    (hd.trans (Slice.within M)) hw hb hℓ' hk ht
  exact ⟨t,B,hB,hf.original,hf.sum,hf.tests⟩

end
end VASS.Ordinary.Raw.Terminal
