import Proofs.Upper.SlotRule.Weak
import Proofs.Upper.SlotRule.Sign
import Proofs.Upper.Mixed.Theorem

/-! Ordinary slot alternatives with threshold-independent counts
for the mixed branch, and an exact embedded route for a weak price. -/

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Store

variable {M N : ℕ}

open Bounds

theorem Reduced.weaken (h : Reduced J K L B) (he : B ≤ M) : Reduced J K L M :=
  ⟨h.run,h.start,h.finish,h.length.trans he,h.updates,h.rank,h.project⟩

theorem PreparedRoute.enlarge (h : PreparedRoute J K L M B)
    (hm : M ≤ N) (hb : B ≤ Q) : PreparedRoute J K L N Q := by
  obtain ⟨h,js,bs,hr,hn,hf⟩ := h
  exact ⟨h.weaken hm,js,bs,hr,hn.trans hb,hf⟩

theorem slot_size (a r e : ℕ) :
    ∃ c, ∀ L,
      let b := scale a r L
      let B := elementary c L
      norm b ≤ B ∧ b ≤ B ∧ 1 ≤ B ∧ L*(2*b+1) ≤ B ∧
        elementary e L ≤ B ∧ (b+1)*elementary e L ≤ B := by
  obtain ⟨g,hg⟩ := allowance a r
  have h := elementary_start (id : ℕ → ℕ)
  have h₁ := h.elementary g
  have h₂ := h.elementary e
  obtain ⟨c,hc⟩ := ((h₁.add h₂).add (.const 1)).add ((h₁.add (.const 1)).mul h₂)
  refine ⟨c,?_⟩
  intro L b B
  have he : elementary g L + elementary e L + 1 +
      (elementary g L+1)*elementary e L ≤ B := hc L
  have hn : norm b ≤ elementary g L := (hg L).1
  have hb : b ≤ elementary g L := by unfold norm at hn;omega
  have ht : L*(2*b+1) ≤ elementary g L := (hg L).2
  exact ⟨by omega,by omega,by omega,by omega,by omega,
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb 1)).trans (by omega)⟩

theorem mixed_factor (h : (b+1)*N ≤ B) (T : ℕ) :
    ((T+1)*b+1)*N ≤ (T+1)*B := by
  apply le_trans _ (Nat.mul_le_mul_left (T+1) h)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ];omega)

theorem slot_rule : SlotRule := by
  obtain ⟨a,r,ha⟩ := visit_outcome
  obtain ⟨e,he⟩ := mixed_route
  obtain ⟨c,hc⟩ := slot_size a r e
  refine ⟨c,?_⟩
  intro d J L T hd hl hv hs hw hf B M
  obtain ⟨hn,hb,h₁,hg,ht,hu⟩ := hc L
  rcases ha J L T hd hl hv hs hw hf B hn with hp|⟨i,hi,hi'⟩|⟨f,hf',hp⟩
  · exact .inl hp
  · by_cases hh : BothSigns J.graph i
    · obtain ⟨K,hK⟩ := he J i L _ hd hl hv hs hw hf hh hi'
      exact .inr (.inl ⟨K,hK.enlarge (mixed_factor hu T) ht⟩)
    · obtain ⟨f,hf',hp⟩ := priced_site hw hi hh hi'
      obtain ⟨K,hK⟩ := weak_route hw hv hp (capacity_le hl hg T)
      exact .inr (.inr ⟨K,f,_,fun j => (hf' j).trans h₁,Nat.mul_le_mul_left _ hb,hK⟩)
  · obtain ⟨K,hK⟩ := weak_route hw hv hp (capacity_le hl hg T)
    exact .inr (.inr ⟨K,f,_,fun j => (hf' j).trans hb,Nat.mul_le_mul_left _ hb,hK⟩)

end VASS.Ordinary.Raw
