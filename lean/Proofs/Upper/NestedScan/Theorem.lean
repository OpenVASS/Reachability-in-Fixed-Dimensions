import Proofs.Upper.NestedScan.Window

/-! A common choice for both sweeps works for the inner and top
modes, with a uniform bound on the first test count. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}

def Sources (T : SourceCondition) (b : ℕ) : Prop :=
    ∀ {d n L r s h U a : ℕ} {top : Bool} (P : Journey d → Prop) (e : Entry)
      (j : Job d) (A : Middle d),
      (top = true → d = 2*r+2) → d ≤ L → e.Fits L → e.cap ≤ n →
      j.tier ≠ .original → Good top (2*r) a P e L j →
      A.Cut j.visit (j.inlet L) (j.outlet L) s h U →
      let B := elementary b (L+s)
      B < h →
      Low j.visit j.active (j.inlet L) (j.outlet L) B ∨
      (∀ C ∈ A.left, T j.visit.graph j.space j.active C n L r B) ∧
      (∀ C ∈ A.right, T (back j.visit.graph) j.space j.active C n L r B)

theorem scans_with {D : ℕ → Prop} {T : SourceCondition}
    (hb : Sources T b) (hh : ∃ c g, ∀ r, 3 ≤ r → D r → Answers T r b c g) : ScanPairs D := by
  obtain ⟨a,g,ha⟩ := hh
  obtain ⟨u,hu⟩ := nested_piece (T := T) (b := b) a g
  obtain ⟨c,hc⟩ := nested_sweep u
  obtain ⟨f,hf⟩ := request_budget g
  refine ⟨b,c,f,?_⟩
  intro r hr hd' top d a n L U l P e j A T R p q z mode hd hn he
     hcap ht hj hl hs hT hR hr' k hq B hB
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
    hd hP hl hused' hg' hJ' (j.left L) (j.right L) hs hT hr (Nat.succ_pos _) hR ?_ ?_ h₃ hq
  · intro C hC
    obtain ⟨good,hwait⟩ := hs.left.parts C hC
    exact hu j.visit.graph j.space j.active C n L U r k R p q (ha r hr hd') hr hn hd hused'.length
      hused'.updates hg' hJ' hresp hR hB (hw C hC) good (hwait.trans (j.left L)) h₁ h₂
  intro C hC
  obtain ⟨good,hwait⟩ := hs.right.parts C hC
  exact hu (back j.visit.graph) j.space j.active C n L U r k R p q (ha r hr hd') hr hn hd
    (by rw [back_length];exact hused'.length) (reverse_update hused'.updates)
    hclosed.reverse.space hJ' hresp hR hB (hv C hC) good (hwait.trans (j.right L)) h₁ h₂

theorem nested_scans {D : ℕ → Prop}
    (hh : ∀ b, ∃ c g, ∀ r, 3 ≤ r → D r → NestedRequests r b c g) : ScanPairs D := by
  obtain ⟨b,hb⟩ := origins
  exact scans_with (T := @Origin) (b := b) hb (hh b)

theorem scan_three : ScanThree := by
  apply nested_scans
  intro b
  obtain ⟨a,g,ha⟩ := three_requests b
  refine ⟨a,g,?_⟩
  rintro r _ rfl
  exact ha

theorem scan_all (h : FurtherRequests) : ScanAll := by
  apply nested_scans
  intro b
  obtain ⟨a,g,ha⟩ := all_of_further h b
  exact ⟨a,g,fun r hr _ => ha r hr⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
