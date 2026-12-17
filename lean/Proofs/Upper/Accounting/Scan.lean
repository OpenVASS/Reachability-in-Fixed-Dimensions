import Proofs.Upper.Accounting.Progress

/-! Every admissible hit can be processed, and all finite paths keep
the common bounds. The descent is the total count of pending sites. -/

namespace VASS.Scan

open Relation

variable {I P : Type} [Fintype I] [Fintype P]
    {R : ℕ → ℕ} {s t : Band P I} {z : List (Mark I)} {p : P}
    {W : P → Finset I} {valid : P → Mark I → Prop} {O : Offers P I}

theorem safe_initial (R : ℕ → ℕ) (W : P → Finset I) (valid : P → Mark I → Prop) :
    Safe R W valid (initial W) := by
  refine ⟨?_,le_rfl,fun _ => Finset.Subset.refl _,fun _ _ h h' => (h' h).elim⟩
  simp only [Band.count,initial,Nat.zero_add]
  exact width_mono _ (Nat.le_add_right _ _)

theorem Safe.refine (h : Safe R W valid s) (hr : Monotone R)
    (hv : ∀ x ∈ z, valid p x) (g : Refines R s t p z) : Safe R W valid t := by
  have gs := g.subset
  obtain ⟨h₁,h₂,h₃,h₄,_,hs,ha⟩ := g
  refine ⟨h₃,h₂.trans h.2.1,fun q i hi => h.2.2.1 q (gs q hi),?_⟩
  intro q i hi ht
  by_cases he : i ∈ s.pending q
  · have eq : q = p := by
      by_contra hne
      exact ht (by rwa [h₄ _ hne])
    subst q
    obtain ⟨x,hx,hxi⟩ := ha i he ht
    exact ⟨x,hv x hx,hxi,fun j hj => (hs j hj _ hx).trans (hr (Nat.sub_le _ _))⟩
  · obtain ⟨x,hx,hxi,hb⟩ := h.2.2.2 q i hi he
    exact ⟨x,hx,(hr h₂).trans hxi,fun j hj => (hb j (gs q hj)).trans (hr h₁.le)⟩

theorem Safe.along (h : Safe R W valid s) (hr : Monotone R)
    (g : ReflTransGen (Next R valid O) s t) : Safe R W valid t := by
  induction g with
  | refl => exact h
  | tail _ he ih =>
    obtain ⟨_,_,hv,hg⟩ := he
    exact ih.refine hr hv.2.1 hg

theorem finish (hr : StrictMono R) (O : Offers P I) (s : Band P I)
    (h : Safe R W valid s) :
    ∃ t, ReflTransGen (Next R valid O) s t ∧
      Safe R W valid t ∧ ∀ p z, ¬ Eligible R valid O t p z := by
  classical
  by_cases he : ∃ q v, Eligible R valid O s q v
  · obtain ⟨q,v,hv⟩ := he
    obtain ⟨t,g⟩ := refine_hit hr h hv.2.2
    have hd := g.drop
    obtain ⟨u,hu,h₁,h₂⟩ := finish hr O t (h.refine hr.monotone hv.2.1 g)
    exact ⟨u,.head ⟨q,v,hv,g⟩ hu,h₁,h₂⟩
  · exact ⟨s,.refl,h,fun p z e => he ⟨p,z,e⟩⟩
termination_by s.count

theorem scan_bound : ScanBound :=
  fun R W valid O hr => finish hr O _ (safe_initial R W valid)

end VASS.Scan
