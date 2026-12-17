import Statements.FixedSetup
import Proofs.Upper.Preparation.Theorem
import Proofs.Upper.Access.Closed

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Finset

variable {d D p q L M B X : ℕ} {G w u v : List (Arc d)} {x y : Config d}
    {J U : Finset (Fin d)} {f : Fin d → ℕ}

def blockCost (d L : ℕ) :=
  let M := Travel.priceSize d L L
  M + d*M + L*(d*(M*L))

theorem detects (h : Blocks G false U f) {z : Stock d} (hz : Available U z) :
    evaluate (signed true f) z < 0 := by
  obtain ⟨i,hi⟩ := h.1
  have hj : i ∈ U := by
    by_contra e
    exact hi.ne' (h.2.1 i e)
  change (∑ j, (↑(-(f j : ℤ)) : ℝ)*z j) < 0
  simp only [Int.cast_neg,Int.cast_natCast,neg_mul,sum_neg_distrib,neg_lt_zero]
  exact sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hz.1 _))
    ⟨i,mem_univ _,mul_pos (by exact_mod_cast hi) (hz.2 i hj)⟩

theorem blocking (hw : Run G x w y) (hg : Linked G x.pc)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) (he : ∀ i ∈ U, x.stock i ≤ X)
    (hf : Stops G x.pc ∅ U f (Travel.priceSize d L L)) (hb : blockCost d L ≤ B) :
    Blocked G x w U f B X := by
  have h : Blocks G false U f := by
    refine ⟨hf.active,hf.supported,?_⟩
    rintro c ⟨⟨r,hc⟩,hne,_⟩
    have hr : SameComponent G x.pc r := by
      cases hc with
      | nil => contradiction
      | cons ha _ => exact hg _ ha
    exact hf.price _ _ hr hc (by simp [Restores])
  dsimp only [blockCost] at hb
  refine ⟨h,fun i => (hf.bounded i).trans (by omega),?_,fun _ hz => detects h hz⟩
  rintro u v z rfl hu
  have hm : ∀ a ∈ G, (pairing (signed true f) a.change).natAbs ≤ d*(Travel.priceSize d L L * L) :=
    fun _ ha => pairing_bound (fun i => by rw [signed_abs];exact hf.bounded i) (hv _ ha)
  apply (h.loss hm hu (hw.cut_unique hu)).trans
  apply (Nat.add_le_add (h.endpoint hf.bounded he) (Nat.mul_le_mul_right _ hl)).trans
  rw [Nat.succ_mul,← mul_assoc d _ X,mul_comm _ X]
  exact Nat.add_le_add (Nat.mul_le_mul_left X (by omega)) (by omega)

theorem gain_or_price (hw : Run G x w y) (hg : Linked G x.pc)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) (he : ∀ i ∈ U, x.stock i ≤ X)
    (hb : blockCost d L ≤ B) :
    (∃ f, Blocked G x w U f B X) ∨
    ∃ g, Walk G x.pc g x.pc ∧ g.length ≤ gainBound d L ∧ ∀ i ∈ U, 1 ≤ effect g i := by
  rcases zero_alternative G x.pc L L ∅ U hl hv with h|⟨f,hf⟩
  · exact .inr (supply_gain hl hv h)
  · exact .inl ⟨f,blocking hw hg hl hv he hf hb⟩

end VASS.Ordinary.Raw.Terminal
