import Proofs.Upper.RankDefect.Origins
import Proofs.Upper.RankDefect.Chunk

/-! One uniform bound on residual requests suffices simultaneously
for the internal ranks and the top-dimensional scans. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem paired_windows_of_requests (hh : RankRequests) : PairedWindows := by
  obtain ⟨b,hb⟩ := origins
  obtain ⟨u,g,hu⟩ := piece_request hh b
  obtain ⟨c,hc⟩ := sweep_window u
  obtain ⟨f,hf⟩ := request_budget g
  refine ⟨b,c,f,?_⟩
  intro r hr
  suffices ∀ top, Windows top (2*r) r b c f from ⟨this false,this true⟩
  intro top d a n L U l P e j A T R p q z mode hd hn he hcap ht hj hl hs hT hR hr' k hq B hB
  rcases hb P e j A mode hd he hcap ht hj hs hB with h | ⟨hw,hv⟩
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
    hd hP hl hused' hg' hJ' (j.left L) (j.right L) hs hT hr' (Nat.succ_pos _) hR ?_ ?_ h₃ hq
  · intro C hC
    obtain ⟨good,hwait⟩ := hs.left.parts C hC
    exact hu j.visit.graph j.space j.active C n L U r k R p q hr hn hd hused'.length
      hused'.updates hg' hJ' hresp hR hB (hw C hC) good (hwait.trans (j.left L)) h₁ h₂
  intro C hC
  obtain ⟨good,hwait⟩ := hs.right.parts C hC
  exact hu (back j.visit.graph) j.space j.active C n L U r k R p q hr hn hd
    (by rw [back_length];exact hused'.length) (reverse_update hused'.updates)
    hclosed.reverse.space hJ' hresp hR hB (hv C hC) good (hwait.trans (j.right L)) h₁ h₂

theorem paired_scans_of_requests (hh : RankRequests) : PairedScans :=
  paired_scans_of_windows (paired_windows_of_requests hh)

theorem paired_requests (hh : RankRequests) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_windows (paired_windows_of_requests hh)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
