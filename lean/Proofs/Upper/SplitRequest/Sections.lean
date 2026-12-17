import Proofs.Upper.SplitRequest.Compact

/-! Extract the concrete supply and payment lists needed by the
middle section. All section lengths and entry points are inherited
from the original visits. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem SplitPlan.sections {j l : ℕ}
    (h : SplitPlan G A T R n K E a l x α (cs++vs++es) ds p q r)
    (hu : Visits G A a b cs) (hv : Visits G A b j vs) (he : Visits G A j l es) :
    ∃ us f g t m, Sections G A T R n K E a b x α cs vs es us f g t m r := by
  obtain ⟨du,ew,hd,hd₁,hd₂⟩ := cut_pairs h.changes.fixed
  obtain ⟨cw,vw,hdu,hc,hv'⟩ := cut_pairs hd₁
  obtain ⟨t,m,hq,ht,hm⟩ := cut_pairs h.split.small
  subst ds du q
  have hc' : Aligned cs cw := hc
  have hv'' : Aligned vs vw := hv'
  have he' : Aligned es ew := hd₂
  have hvalid : ∀ C ∈ cw++vw++ew, C.Valid G A := fun C hC => (h.visits.mem hC).2.2
  have hu₀ := hc'.visits hu (by
    intro C hC
    exact hvalid _ (List.mem_append_left _ (List.mem_append_left _ hC)))
  have hv₀ := hv''.visits hv (by
    intro C hC
    exact hvalid _ (List.mem_append_left _ (List.mem_append_right _ hC)))
  have he₀ := he'.visits he (by
    intro C hC
    exact hvalid _ (List.mem_append_right _ hC))
  have hl : t.length = (cw++vw).length :=
    ht.length_eq.symm.trans hd₁.length_eq
  obtain ⟨hpaid,hcost⟩ := pool_sections hv₀ he₀ h.paid
  obtain ⟨ha,hcst⟩ := pool_split h hcost
  exact ⟨cw,pooled vw,pooled ew,t,m,hu₀,hc',hv''.pooled hv₀,he'.pooled he₀,ht,hm,
    h.split.large,hpaid,fun v hv => h.split.signs v (List.mem_append_left _ hv),
    h.aligned hl,h.split.silent,h.split.zero,h.small,hcst,ha,h.regular.left.left⟩

end VASS.Ordinary.Raw.Terminal.Retain
