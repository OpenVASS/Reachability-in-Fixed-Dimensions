import Proofs.Upper.Reported.Product
import Proofs.Upper.WalkPrices.Error
import Proofs.Upper.Ordered.Counts
import Proofs.Upper.Lineup.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

noncomputable section

variable {d h l r c M N P R W S Q T D E : ℕ} {I : Panel d l r}

namespace Panel

variable {H : History d l} {m : Fin l → Fin r → ℕ} {f : Fin l → Row d}

theorem Original.counts (ho : I.Original H M E) (hd : 0 < I.period) :
    ∃ m : Fin l → Fin r → ℕ,
      ∀ k, Erased (H.visit k).graph (H.visit k).word
        ((I.interval (fractions I.period m) H.z).gain k) := by
  have hs (k : Fin l) := old_counts _ _ _ _ _ _ (ho.actual k).run.walk hd (ho.actual k).cover
  exact ⟨fun k => (hs k).choose,fun k => (hs k).choose_spec⟩

theorem error_le : E ≤ error M E := Nat.le_add_left E _

theorem Original.shadow (ho : I.Original H M E)
    (he : ∀ k, Erased (H.visit k).graph (H.visit k).word
      ((I.interval (fractions I.period m) H.z).gain k)) :
    I.Shadow (fractions I.period m) H.z (error M E) := by
  have hh : (E : ℝ) ≤ (error M E : ℝ) := Nat.cast_le.mpr error_le
  refine ⟨Nat.cast_nonneg _,?_,fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    fun _ _ => Nat.cast_nonneg _,fun j => (ho.start j).trans hh,fun j => (ho.finish j).trans hh,
    fun k => (ho.actual k).balance (he k)⟩
  have ha := ho.sides
  cases ht : I.ends with
  | fixed => trivial
  | scanned U V s t =>
    rw [ht,Sides.Design] at ha
    have hm {a : Stock d} {u : List (Slice d)} (h : Slice.Design I.active E a u) :
        Slice.Design I.active (error M E) a u := by
      induction u generalizing a with
      | nil => trivial
      | cons A u ih =>
        rw [Slice.Design] at h ⊢
        exact ⟨fun i hi b c e => (neg_le_neg hh).trans (h.1 i hi b c e),ih h.2⟩
    exact ⟨hm ha.1,hm ha.2⟩

theorem limit_eq (d l M R E : ℕ) :
    Lineup.reading d l M R (error M E) = (limit d l M R E : ℝ) := by
  unfold Lineup.reading limit
  simp only [priceReading,cutSize,Visits.allowance,driftBound,Nat.cast_add,Nat.cast_mul]

end Panel
end
end VASS.Ordinary.Raw.Terminal
