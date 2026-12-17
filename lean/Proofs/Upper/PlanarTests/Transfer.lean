import Statements.PlanarTests
import Proofs.Upper.ScanTickets.Closed
import Proofs.Upper.VisitRule.Rank

/-! Both kinds of permitted site are silent. Consequently sufficiency of
tests on the silent space applies to every prefix of the selected sites. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}

open Outer

variable {G : List (Arc d)} {C : Chunk d} {M h k a b : ℕ} {Y : Site d} {t : List (Site d)}

theorem silent_site (hg : cycleSpace G ≤ H) (hy : Permitted G C M h k Y) :
    Y.move ∈ silentSpace H C.waiting := by
  obtain ⟨hr,hs,he,_⟩ := hy
  rw [← he]
  have hc : CoversClosed Y.graph H := fun _ _ hw => hg (closed_space (hw.mono hs))
  rcases hr.offered with ⟨_,I,hI,f,r,hf,_,e⟩ | ⟨_,I,hI,f,r,hf,_,e⟩
  · rw [← e]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    obtain ⟨w,hw,he⟩ := hf i
    rw [← he]
    exact ⟨hc _ _ hw.trace,fun j hj => by simp [liftRow,hw.zero j hj]⟩
  · rw [← e]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    obtain ⟨w,hw,he,_⟩ := hf i
    rw [← he]
    exact ⟨hc.balanced hw.sub hw.balanced,fun j hj => by simp [liftRow,hw.zero j hj]⟩

theorem silent_sites (hg : cycleSpace G ≤ H) (ht : AtPeaks G C M h a b t) :
    ∀ z ∈ t.map Site.move, z ∈ silentSpace H C.waiting := by
  induction ht with
  | nil => simp
  | cons _ _ hy _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · rw [h];exact silent_site hg hy
    exact ih z h

theorem Sufficient.paid (h : Sufficient H R T) (hx : x ∈ H)
    (hm : ∀ z ∈ p, z ∈ H) (hp : Paid R x p) : Paid T x p := by
  intro u hu
  have hs : u.sum ∈ H := by
    have he : ∀ z ∈ u, z ∈ H := fun z hz => hm z (hu.subset hz)
    clear hp hm hu
    induction u with
    | nil => exact H.zero_mem
    | cons a u ih =>
      rw [List.sum_cons]
      exact H.add_mem (he _ (List.mem_cons_self ..))
        (ih fun _ hz => he _ (List.mem_cons_of_mem _ hz))
  exact h (x+u.sum) (H.add_mem hx hs) (hp _ hu)

theorem service_transfer : ServiceTransfer := by
  intro d a b M h N G C H R T x m hg hx hs ho
  obtain ⟨t,ht,hl,he,hp⟩ := ho
  exact ⟨t,ht,hl,he,hs.paid hx (silent_sites hg ht) hp⟩

end VASS.Ordinary.Raw.Terminal.Redemption
