import Statements.FinalRequest
import Proofs.Upper.PhysicalRequest.Theorem

/-! The backward pass begins with the requested terminal stock. The forward pass preserves that request as the actual entrance is enlarged. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L E : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

theorem final_request : FinalRequest := by
  intro d P G A T R K hk h hr a b cs x α w hv hp ha hl hw hmass
  induction hv generalizing x with
  | nil =>
    simp only [moves_nil,List.sum_nil,add_zero] at hw
    have hc : mass T w ≤ requestCost d K 0 * α := hmass.trans
      (le_mul_of_one_le_left ha (by exact_mod_cast
        (show 1 ≤ requestCost d K 0 by simp [requestCost])))
    refine ⟨w,hw,hc,fun z hz => ⟨[],[],.nil _,.nil,?_,.nil,?_,?_,fun _ => by
      simp only [List.take_nil]; exact .refl _⟩⟩
    · intro u hu i hi
      obtain rfl := List.eq_nil_of_prefix_nil hu
      simpa using (hw.nonneg i hi).trans (hz i hi)
    · simp only [moves_nil,travel_nil,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) ha
    simpa using hz
  | @cons C b cs hv _ ih =>
    rw [moves_cons,List.sum_append,← add_assoc] at hw
    rw [moves_cons] at hp
    obtain ⟨y,hy,hc,go⟩ := ih _ hp.last hl.tail hw
    obtain ⟨q,ho,hb,hm⟩ := h.forget C hv x y hp.first hy.nonneg hy.reduced
    obtain ⟨t,ht,hg,he,htotal⟩ := renew_physical h hv hy ho hb hm
    have hreq : Request T R x (reduce R x y q) := reduce_request hm.paid hy.nonneg
    refine ⟨_,hreq,reduce_cost ha (fun _ => hl.entry) hy.nonneg hm.cost hc,?_⟩
    intro z hz
    have hz' := actual he hk hz
    obtain ⟨ds,r,hd,hr',hs,hu,hcost,hex,heq⟩ := go _ hz'.exit
    refine ⟨replace C t::ds,_,.cons (valid_replace hv ht) hd,hr'.cons hg (signs hr hreq hy he),
      hz'.paid.append hs,regular hz' hu C,physical_step ha hc htotal hcost,?_,
      prefix_accounts hg heq⟩
    rw [moves_cons,List.sum_append,← add_assoc]
    exact hex

end VASS.Ordinary.Raw.Terminal.Retain
