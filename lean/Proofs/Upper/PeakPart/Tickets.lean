import Statements.PeakTickets
import Proofs.Upper.PeakPart.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d l z D S P R W T Q H K X r : ℕ} {G : List (Arc d)} {B : Part d}
    {m : Check d → Row d} {f : Check d → List (Arc d)} {s : List (Event d)}
    {a b : List (Check d)} {g : Row d} {i : Fin d}

theorem peak_tickets : PeakTickets := by
  classical
  intro d X _ B G h H S Q T D m hh hd ht
  have hz (j) (hj : j ∈ B.stops) (i) (hi : i ∈ B.waiting) : m j i = 0 := by
    obtain ⟨Y,n,P,x,M,e,_,_,hy,_,ha,he,_⟩ := ht j hj
    have hp (k) : P.column k i = 0 := by
      obtain ⟨b,hb,eq⟩ := ha.block k
      rw [← eq]
      exact hb.zero i (hy.symm ▸ hi)
    rw [he]
    simp [Pool.move,hp]
  have play (j : Check d) : ∃ w, j ∈ B.stops → ∃ U,
      Playback G U (B.project j.pc) j.bill (m j) T D Q Q (T*S^139) w ∧
      ∀ a b, B.script = a ++ .stop j :: b → ∀ i ∈ B.waiting,
        ¬Reaches B.old (bare a) i H → i ∈ U := by
    by_cases hj : j ∈ B.stops
    · obtain ⟨Y,n,P,x,M,e,hg,hp,hy,hf,ha,he,hb⟩ := ht j hj
      have hs : (∑ k, (h ∘ e) k) ≤ S := by
        change (∑ k, h (e k)) ≤ S
        rw [← sum_image (f := h) hf.injOn]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hh
      obtain ⟨w,hw⟩ := ha.play D hd (h ∘ e) hs
      rw [hp,← he] at hw
      refine ⟨w,fun _ => ⟨Y.guard.filter fun i => x i ≤ j.bill i,
        ⟨⟨hw.paid.trace.mono hg,?_,?_⟩,hw.length,hw.residue,hw.error,hw.guard⟩,
        fun a b e i hi hn => mem_filter.mpr (hb a b e i hi hn)⟩⟩
      · intro u v hv i hi
        obtain ⟨hu,he⟩ := mem_filter.mp hi
        exact (hw.paid.legal _ _ hv _ hu).trans (add_le_add he le_rfl)
      · exact fun i hi => hw.paid.zero _ (mem_filter.mp hi).1
    · exact ⟨[],fun he => (hj he).elim⟩
  choose f hf using play
  exact ⟨f,hz,hf⟩

end VASS.Ordinary.Raw.Terminal
