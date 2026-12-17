import Proofs.Upper.PhysicalRequest.Renew

/-! On the backwards pass only feasibility is needed. Renewing the
plan at its reduced entrance gives the physical bound, valid also
when a larger actual entrance is used. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

theorem physical_request : PhysicalRequest := by
  intro d P G A T R K hk h hr a b cs x α hv hp ha hl
  induction hv generalizing x with
  | nil =>
    obtain ⟨y,hy,hc⟩ := last_request R K (fun _ hi => hp.start hi) ha (fun _ => hl.entry)
    refine ⟨y,hy,hc,fun z hz => ⟨[],[],.nil _,.nil,?_,.nil,?_,fun _ => by simp only [List.take_nil]; exact .refl _⟩⟩
    · intro u hu i hi
      obtain rfl := List.eq_nil_of_prefix_nil hu
      simpa using (hy.nonneg i hi).trans (hz i hi)
    simp only [moves_nil,travel_nil,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ha
  | @cons C b cs hv _ ih =>
    rw [moves_cons] at hp
    obtain ⟨y,hy,hc,go⟩ := ih _ hp.last hl.tail
    obtain ⟨q,ho,hb,hm⟩ := h.forget C hv x y hp.first hy.nonneg hy.reduced
    obtain ⟨t,ht,hg,he,htotal⟩ := renew_physical h hv hy ho hb hm
    have hw : Request T R x (reduce R x y q) := reduce_request hm.paid hy.nonneg
    refine ⟨_,hw,reduce_cost ha (fun _ => hl.entry) hy.nonneg hm.cost hc,?_⟩
    intro z hz
    have hz' := actual he hk hz
    obtain ⟨ds,r,hd,hr',hs,hu,hcost,heq⟩ := go _ hz'.exit
    exact ⟨replace C t::ds,_,.cons (valid_replace hv ht) hd,hr'.cons hg (signs hr hw hy he),
      hz'.paid.append hs,regular hz' hu C,physical_step ha hc htotal hcost,
      prefix_accounts hg heq⟩

end VASS.Ordinary.Raw.Terminal.Retain
