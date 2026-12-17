import Statements.Eight
import Proofs.Upper.WindowPass.Theorem
import Proofs.Upper.OuterPorts.Active

/-! A short graph of rank seven already fits the allowance fixed
at entry. At rank six there is no length restriction. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c g p q r k m : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem long_frame (hj : Good true 6 a P e L j) (ht : j.tier ≠ .original)
    (h : ¬RankAllowance (dimension j.space) j.visit.graph.length d 3 k)
    (hk : e.cap+d+1 ≤ k) :
    Framed j.visit j.space L ∧ LocalBound j.visit (j.task e L).component ∧
      (j.task e L).component = e.cap ∧ dimension j.space = 7 := by
  have hv := hj.1
  unfold Valid at hv
  cases eq : j.tier with
  | original => exact (ht eq).elim
  | last =>
    simp only [eq] at hv
    exact (h (.inl hv.2.2.1.le)).elim
  | framed =>
    simp only [eq] at hv
    obtain ⟨_,_,dim,hl,short|⟨frame,_⟩⟩ := hv
    · exact (h (.inr ⟨dim.le,by have := short.1; omega⟩)).elim
    have comp : (j.task e L).component = e.cap := by simp [Job.task,eq]
    exact ⟨frame,(by rw [comp]; exact hl),comp,dim⟩

theorem eight_windows (h : Outer.PaidScan 8 3) : ∃ b c g, Windows true 6 3 b c g := by
  obtain ⟨b,c,g,paid⟩ := h
  obtain ⟨a,ordinary⟩ := rank_scan
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨w,hw⟩ := ((f.add f).add (.const (scanCost 8))).add (f.elementary g)
  refine ⟨b,a+c,w,?_⟩
  intro d m n L U l P e j A T R p q z mode hd hn he hc ht hj hl cut track hR hk k len B gap
  have eq : d = 8 := mode rfl
  subst d
  have hv := ((hj.1.prepare ht he le_rfl).1)
  have cost : n+n+scanCost 8+elementary g n ≤ elementary w n := hw n
  have bound : e.cap+8+1 ≤ k := by unfold k; omega
  have pos : 1 ≤ k := Nat.succ_pos _
  by_cases allow : RankAllowance (dimension j.space) j.visit.graph.length 8 3 k
  · have hlen := (Nat.add_le_add_left (Scan.width_mono 8 (Nat.add_le_add_right
      (by unfold k; omega : scanCost 8 ≤ k) z)) p).trans len
    obtain ⟨x,y,hxy,scan⟩ := ordinary _ A T _ _ _ _ L _ U R p q z 3 k hd hv.small hl
      hv.used hv.space hv.supported hv.left hv.right cut track hk pos allow hR hlen
    exact .inr ⟨x,y,hxy,scan.relax (selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl le_rfl)
      le_rfl (selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl le_rfl)⟩
  obtain ⟨frame,localCap,hP,dim⟩ := long_frame hj ht allow bound
  have hsmall : elementary g n+1 ≤ k := by unfold k; omega
  have hlen := (Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right hsmall z)) p).trans len
  rcases paid j.visit A T j.active (j.inlet L) (j.outlet L) j.space L _ U R p q z n hn
      (hP.le.trans hc) hd hv.small hl frame localCap hv.supported
      (Outer.active_responsive _) hv.left hv.right cut track hk dim.le hR hlen gap
    with low | ⟨x,y,hxy,scan⟩
  · exact .inl low
  exact .inr ⟨x,y,hxy,scan.relax (selectionCost.mono (Nat.le_add_left ..) le_rfl hsmall le_rfl)
    le_rfl (selectionCost.mono (Nat.le_add_left ..) le_rfl hsmall le_rfl)⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
