import Proofs.Upper.SidePayment.Pay

/-! Pay the late residuals at the second complete section.
Only the old visit boundaries in this section need a reserve because
the original movements are pooled one visit at a time. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem RoomAt.pooled (h : RoomAt D S x cs δ) :
    Ledger.Paid (D \ S) (x-(fun _ => δ)) (Retain.pooled cs) := by
  intro u hu i hi
  obtain ⟨us,hus,rfl⟩ := List.prefix_map_iff.mp hu
  have he : (Retain.pooled us).sum = (moves us).sum := by
    clear hus hu
    induction us with
    | nil => rfl
    | cons C us ih =>
      rw [moves_cons,List.sum_append]
      change (C.moves.sum :: Retain.pooled us).sum = _
      rw [List.sum_cons,ih]
  change 0 ≤ x i-δ + (Retain.pooled us).sum i
  rw [he]
  have hr := h us hus i hi
  rw [Pi.add_apply] at hr
  linarith only [hr]

theorem pay_last (ha : Assigned Visit.letter Letter.generates us q)
    (hu : Greedy.Uses Visit.letter Ω us) (hf : Greedy.Full Visit.letter Ω vs)
    (hv : Visits G A a b vs) (hp : Ledger.Paid D x (moves vs))
    (hr : RoomAt D S x vs δ) (hs : S ⊆ D)
    (hneg : ∀ i ∈ S, expense q i + q.sum i ≤ 0)
    (hpos : ∀ i ∈ D \ S, expense q i + q.sum i ≤ 2*δ) :
    ∃ v, Assigned Visit.letter Letter.generates vs v ∧
      Ledger.Paid D (x-q.sum) v ∧ Preserves (q++moves vs) v := by
  have hc : Assigned Visit.letter Letter.generates vs (Retain.pooled vs) := hv.coarsens.2
  obtain ⟨_,v,_,_,ha',_,he,go⟩ := stock_ledger _ _ _ _ _ _ _ hu hf ha hc
  refine ⟨v,ha',?_,((Preserves.refl _).append hv.coarsens.1.preserves).trans he⟩
  have h₁ := go S x 0 (paid_coarsen hv.coarsens.1 (hp.sub hs)) (by simpa using hneg)
  have h₂ := go (D \ S) (x-(fun _ => δ)) (fun _ => δ) hr.pooled hpos
  rw [add_zero] at h₁
  rw [sub_add_cancel] at h₂
  intro u hu' i hi
  by_cases hi' : i ∈ S
  · exact h₁ u hu' _ hi'
  exact h₂ u hu' _ (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)

end VASS.Ordinary.Raw.Terminal.Redemption
