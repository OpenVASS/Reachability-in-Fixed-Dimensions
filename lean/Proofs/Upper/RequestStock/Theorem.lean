import Proofs.Upper.RequestStock.Forward

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

theorem last_request (R : Finset (Fin d)) (K : ℕ) (hx : ∀ i ∈ T, 0 ≤ x i)
    (ha : 0 ≤ α) (hl : ∀ i ∈ R, x i ≤ α) :
    ∃ y, Request T R x y ∧ mass T y ≤ requestCost d K 0 * α := by
  let y : Stock d := fun i => if i ∈ R then x i else 0
  refine ⟨y,⟨fun i hi => ?_,fun i hi => ?_,fun _ hi => if_pos hi⟩,?_⟩
  · unfold y
    split
    · exact hx i hi
    exact le_rfl
  · unfold y
    split
    · exact le_rfl
    exact hx i hi
  have hm : mass T y ≤ mass T (fun _ => α) := by
    apply mass_le
    intro i _
    unfold y
    split
    · exact hl i ‹_›
    exact ha
  apply (hm.trans (mass_const ha)).trans
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr _) ha
  simp [requestCost]
  omega

theorem request_stock : RequestStock := by
  intro d P G A T R K hk h hr a b cs x α hv hp ha hl
  induction hv generalizing x with
  | nil =>
    obtain ⟨y,hy,hc⟩ := last_request R K (fun _ hi => hp.start hi) ha (fun _ => hl.entry)
    refine ⟨y,hy,hc,fun z hz => ⟨[],[],.nil _,.nil,?_,.nil,by simp⟩⟩
    intro u hu i hi
    obtain rfl := List.eq_nil_of_prefix_nil hu
    simpa using (hy.nonneg i hi).trans (hz i hi)
  | @cons C b cs hv _ ih =>
    rw [moves_cons] at hp
    obtain ⟨y,hy,hc,go⟩ := ih _ hp.last hl.tail
    obtain ⟨q,ho,hb,hm⟩ := h C hv x y hp.first hy.nonneg hy.reduced
    obtain ⟨t,ht,hg,he⟩ := renew h hv hy ho hb hm
    have hw : Request T R x (reduce R x y q) := reduce_request hm.paid hy.nonneg
    refine ⟨_,hw,reduce_cost ha (fun _ => hl.entry) hy.nonneg hm.cost hc,?_⟩
    intro z hz
    have hz' := actual he hk hz
    obtain ⟨ds,r,hd,hr',hs,hu,hk'⟩ := go _ hz'.exit
    exact ⟨replace C t::ds,_,.cons (valid_replace hv ht) hd,hr'.cons hg (signs hr hw hy he),
      hz'.paid.append hs,regular hz' hu C,cost_all ha hy.nonneg hc he.cost hk' C⟩

end Retain
end VASS.Ordinary.Raw.Terminal
