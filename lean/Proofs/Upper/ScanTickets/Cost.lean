import Proofs.Upper.ScanTickets.Rows
import Proofs.Upper.Assembly.Size
import Mathlib.Tactic.Linarith

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

variable {M c n L : ℕ} {A : Slice d} {k : Segment d} {g : Row d}
  {s : List (Slice d)} {t : List (Segment d)} {b : Row d}

theorem Assembly.gather_bound {α β : Type} [Fintype α] (f : α → β) (h : Function.Injective f)
    (a : α → ℤ) (ha : ∀ j, (a j).natAbs ≤ K) (x : β) : (gather f a x).natAbs ≤ K := by
  by_cases hx : ∃ j, f j = x
  · obtain ⟨j,rfl⟩ := hx
    simpa [gather,h.eq_iff] using ha j
  · push Not at hx
    simp [gather,hx]

namespace Slice
variable {B : A.Bookings}

theorem within (M : ℕ) : M ≤ ticketSize M := by unfold ticketSize;nlinarith

theorem vars (h : A.Ready G J c H M W S Q T D) (hv : A.Valid B G H M S Q T) (hd : d ≤ M) :
    Fintype.card (Vars B) ≤ ticketSize M := by
  have hh : Fintype.card A.Stops ≤ M := by
    rw [Fintype.card_coe]
    exact (List.toFinset_card_le _).trans h.times
  have hn (j : A.Stops) : Fintype.card (Fin (B j).n) ≤ M := by
    rw [Fintype.card_fin]
    exact (hv.ticket j).few.trans hd
  exact (Assembly.card_sigma hn).trans
    ((Nat.mul_le_mul_right _ hh).trans (by unfold ticketSize;nlinarith))

theorem size (hv : A.Valid B G H M S Q T) (hu : D ≤ 2^M) (j : Check d)
    (hj : j ∈ A.part.stops) : Fits (2^(ticketSize M)) (mat B D j) := by
  let z : A.Stops := ⟨j,List.mem_toFinset.mpr hj⟩
  intro i x
  change (mat B D z i x).natAbs ≤ _
  rw [row_eq]
  apply Assembly.gather_bound _ (inj B z)
  intro t
  rw [entry,Int.natAbs_mul,Int.natAbs_natCast]
  apply (Nat.mul_le_mul hu ((hv.ticket z).size t i)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold ticketSize
  nlinarith [hv.bits z]

theorem valid (h : A.Ready G J c H M W S Q T D) (hv : A.Valid B G H M S Q T)
    (hd : d ≤ M) (hu : D ≤ 2^M) (hc : CoversClosed G V)
    (hg : (segment B D g).ref.Selected G H S Q T W) :
    (segment B D g).Valid G J V H (ticketSize M) W S Q T D := by
  obtain ⟨_,_,_,_,hp,_⟩ := h.peak
  refine ⟨hg,h.records,booked hv,h.active,h.waiting,
    (hc.pull hp.project).generated hg.1.origin,
    fun _ => in_span hv hc (fun _ e => e) _,h.times.trans (within _),
    vars h hv hd,size hv hu,?_⟩
  intro j
  exact div_nonneg (hv.positive j.1 j.2) (Nat.cast_nonneg _)

end Slice
end
end VASS.Ordinary.Raw.Terminal
