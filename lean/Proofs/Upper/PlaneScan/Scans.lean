import Proofs.Upper.PlaneScan.Source
import Proofs.Upper.AffineReply.Scans

/-! Assemble the two sweeps for nonoriginal jobs in the common
plane. The request count and the rank of the lower replies are
unchanged when physical width is decoupled from the rank cap. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer Pair Bounds

private theorem scans_with {b : ℕ} (hb : Sources b)
    (hh : ∃ c g, ∀ r, 3 ≤ r → Answers (@Routed) r b c g) : Scans := by
  obtain ⟨a,g,ha⟩ := hh
  obtain ⟨u,hu⟩ := nested_piece (T := @Routed) (b := b) a g
  obtain ⟨c,hc⟩ := nested_sweep u
  obtain ⟨f,hf⟩ := request_budget g
  refine ⟨b,c,f,?_⟩
  intro r hr d a n L U l P e j A T R p q z hd hn he
     hcap ht hj hl hs hT hR hr' k hq B hB
  rcases hb P e j A hd he hcap ht hj hs hB with h | ⟨hw,hv⟩
  · exact .inl h
  right
  obtain ⟨h₁,h₂,h₃⟩ := hf d n hn
  obtain ⟨hused,hg,hJ,hP,_,_,_,_,_⟩ := (hj.1.prepare ht he le_rfl).1
  have hused' : Used j.visit L := hused
  have hg' : cycleSpace j.visit.graph ≤ j.space := hg
  have hJ' : Supported j.active j.space := hJ
  have hresp : Responsive j.active j.space := active_responsive _
  have hclosed : CoversClosed j.visit.graph j.space := fun _ _ h => hg' (closed_space h)
  refine hc j.visit A T j.active _ _ j.space L _ U R p q z r k (requestWidth d g n)
    hd hP hl hused' hg' hJ' (j.left L) (j.right L) hs hT hr (Nat.succ_pos _) hR ?_ ?_ h₃ hq
  · intro C hC
    obtain ⟨good,hwait⟩ := hs.left.parts C hC
    exact hu j.visit.graph j.space j.active C n L U r k R p q (ha r hr) hr hn hd hused'.length
      hused'.updates hg' hJ' hresp hR hB (hw C hC) good (hwait.trans (j.left L)) h₁ h₂
  intro C hC
  obtain ⟨good,hwait⟩ := hs.right.parts C hC
  exact hu (back j.visit.graph) j.space j.active C n L U r k R p q (ha r hr) hr hn hd
    (by rw [back_length];exact hused'.length) (reverse_update hused'.updates)
    hclosed.reverse.space hJ' hresp hR hB (hv C hC) good (hwait.trans (j.right L)) h₁ h₂

theorem scans_affine (h : AffineRequests) : Scans := by
  obtain ⟨b,hb⟩ := routed_sources
  apply scans_with (b := b) hb
  obtain ⟨a,u,ha⟩ := positive_requests b
  obtain ⟨c,v,hc⟩ := three_requests b
  obtain ⟨f,w,hf⟩ := h
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨g,hg⟩ := ((e.elementary u).add (e.elementary v)).add (e.elementary w)
  refine ⟨a+c+f,g,?_⟩
  intro r hr d G H J C n L s h U hd hd' hl hv he hj hw ht ho hs
  have hq : elementary u n + elementary v n + elementary w n ≤ elementary g n := hg n
  rcases ho with hsource | ⟨hsmall,hle,hpos,hcase⟩
  · by_cases high : 4 ≤ r
    · exact NestedReply.relax (hf G H J C n L s h U high hd hd' hl hv he hj hw hsource hs)
        (by omega) (by omega)
    obtain rfl : r = 3 := by omega
    exact NestedReply.relax (hc G H J C n L s h U hd hd' hl hv he hj hw ht (Pair.affine_three hsource) hs)
      (by omega) (by omega)
  exact NestedReply.relax (ha G H J C n L s h U hr hd hd' hl hv he hj hw hs hsmall hle hpos hcase)
    (by omega) (by omega)

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
