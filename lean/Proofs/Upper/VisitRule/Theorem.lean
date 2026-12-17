import Proofs.Upper.VisitRule.Budget

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

theorem short_tour (hs : J.instanceOf.stronglyConnected) (hl : J.graph.length ≤ L) :
    ∃ R, Tour J.graph J.start.pc R ∧ R.length ≤ L*(2*L+1) := by
  obtain ⟨R,hR,he,hr⟩ := Tour.through hs (p := J.start.pc) (.inl rfl) J.graph (List.Subset.refl _)
  exact ⟨R,⟨hR,he⟩,hr.trans (Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _))⟩

/-- Retain the failure certificate before making any product.
A low physical reading and a weak cycle price need different
component counts higher up in the rank descent. -/
theorem visit_outcome :
    ∃ a r, ∀ {d : ℕ} (J : Journey d) (L T : ℕ),
      d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
      J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish →
      (∀ i, Silent J.graph i → Floor J.graph J.start i ∧ Floor (back J.graph) J.finish i) →
      let b := scale a r L
      ∀ B, norm b ≤ B →
        (∃ P, Sheet.Describes P J B T) ∨
        (∃ i, ¬Silent J.graph i ∧ Limited J.graph J.start J.word i ((T+1)*b)) ∨
        ∃ f, (∀ i, (f i).natAbs ≤ b) ∧ LowCost J.graph J.word f ((T+1)*b) := by
  classical
  obtain ⟨a,ha⟩ := preparation
  obtain ⟨r,hr⟩ := abundance
  refine ⟨a,r,?_⟩
  intro d J L T hd hl hv hs hw hfloors b B hB
  have hL : L ≤ b := by unfold b scale;omega
  have hA : elementary a L ≤ b := by unfold b scale;omega
  have hD : elementary r L ≤ b := by unfold b scale;omega
  rcases hr _ _ _ _ L T hd hl hv hw with
    ⟨m,C,W,n,hC,hm,hS,hW,hW',hn,hmin⟩|⟨f,hf,hg,hp,he⟩
  · let S := Finset.univ.filter fun i => ¬ Silent J.graph i
    have hi (i) (h : i ∉ S) : Silent J.graph i :=
      Classical.byContradiction fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    have hx (i) (h : i ∉ S) := (hfloors i (hi _ h)).1
    have hy (i) (h : i ∉ S) := (hfloors i (hi _ h)).2
    rcases ha _ _ _ _ S L T hd hl hv hs hw hx hy with ⟨i,h,hlim⟩ | ⟨h₁,h₂⟩
    · exact .inr (.inl ⟨i,(Finset.mem_filter.mp h).2,fun _ _ _ e g =>
        (hlim _ _ _ e g).trans (Nat.mul_le_mul_left _ hA)⟩)
    · left
      obtain ⟨R,hR,hR'⟩ := short_tour hs hl
      have hR'' : R.length ≤ b := hR'.trans (by unfold b scale;omega)
      obtain ⟨A,hp,hf,hg⟩ := h₁.mono hA
      obtain ⟨D,hp',hf',hg'⟩ := h₂.mono hA
      have hv' : BoundUpdates J.graph b := fun _ h i => (hv _ h i).trans hL
      refine ⟨sheet J.start J.finish S A D C W b,
        sheet_size (hl.trans hL) hv' hC (hm.trans hD) hW (hW'.trans hL) hB,
        sheet_holds hn hg hg' hmin b,?_⟩
      intro x y k t ht he hm' hk
      exact sheet_restore (hl.trans hL) hv' hi hC (hS.trans hD) hR hR'' hW
        (hW'.trans hL) hp hp' hf hf' hB x y k ht he hm' hk
  · exact .inr (.inr ⟨f,fun i => (hf i).trans hD,hg,hp,
      fun _ _ e => (he _ _ e).trans (Nat.mul_le_mul_left _ hD)⟩)

/-- Edge coverage is used only to establish the two potential floors.
When every coordinate changes along some cycle it is vacuous. -/
theorem visit_with_floors :
    ∃ c, ∀ {d : ℕ} (J : Journey d) (L T : ℕ),
      d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
      J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish →
      (∀ i, Silent J.graph i → Floor J.graph J.start i ∧ Floor (back J.graph) J.finish i) →
      let B := elementary c L
      (∃ P, Sheet.Describes P J B T) ∨ ∃ K, Reduced J K L ((T+1)*B) := by
  obtain ⟨a,r,ha⟩ := visit_outcome
  obtain ⟨c,hc⟩ := allowance a r
  refine ⟨c,?_⟩
  intro d J L T hd hl hv hs hw hfloors B
  rcases ha J L T hd hl hv hs hw hfloors B (hc L).1 with
    h|⟨i,hi,hlim⟩|⟨f,_,_,⟨u,hu,hf⟩,he⟩
  · exact .inl h
  · unfold Silent at hi
    push Not at hi
    obtain ⟨u,hu,he⟩ := hi
    exact .inr (lower hw hl hv le_rfl (hc L).2
      ⟨u,hu,by rw [cost,Eliminate.pair_unit];exact he⟩ (limit_cost hw hlim))
  · exact .inr (lower hw hl hv le_rfl (hc L).2 ⟨u,hu,hf.ne'⟩ he)

theorem visit_rule : VisitRule := by
  obtain ⟨c,hc⟩ := visit_with_floors
  refine ⟨c,?_⟩
  intro d J L T hd hl hv hs hw hsub
  apply hc _ _ _ hd hl hv hs hw
  intro i hi
  have hr := (links (x := J.start) (y := J.finish) (G := J.graph) hs).2.2
  exact ⟨floor_of_visit hw hsub hr hi,
    floor_of_visit hw.reverse (back_subset hsub) (across hr) hi.reverse⟩

end VASS.Ordinary.Raw
