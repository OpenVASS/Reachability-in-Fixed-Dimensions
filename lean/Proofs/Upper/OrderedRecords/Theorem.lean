import Proofs.Upper.OrderedRecords.Compress
import Proofs.Upper.OrderedRecords.Gaps
import Mathlib.Tactic.Linarith

/-! WA Lemma E.1. The loss is charged only for the discarded layers.
Compression is used to test feasibility and costs no further weight. -/

namespace VASS.Linear.Records

open Finset
open scoped Classical

variable {V : Type} {l w a n d r t u k c b : ℕ} {X : Records V l}
    {P Q : Finset V} {s z y g : Finset ℕ} {f : ℕ → V → Fin (l+1)} {m : ℕ → ℝ}

theorem merge_loss (C : ℕ → ℕ) (G : ℕ → Finset ℕ)
    (hg : ∀ i, G i ⊆ z.filter fun t => C t = i)
    (h : ∀ i, (a : ℝ) * (∑ t ∈ (z.filter fun t => C t = i) \ G i, m t)
       ≤ (w : ℝ) * ∑ t ∈ z with C t = i, m t) :
    (a : ℝ) * (∑ t ∈ z, m t) - a * (∑ t ∈ (z.image C).biUnion G, m t)
      ≤ w * ∑ t ∈ z, m t := by
  have hd : (↑(z.image C) : Set ℕ).PairwiseDisjoint G := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro t hi hj
    exact hij ((mem_filter.mp (hg i hi)).2.symm.trans (mem_filter.mp (hg j hj)).2)
  have e := sum_le_sum (s := z.image C) (fun i _ => h i)
  simp_rw [sum_sdiff_eq_sub (hg _),mul_sub] at e
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_fiberwise_of_maps_to (g := C) (fun _ ht => mem_image_of_mem C ht)] at e
  rw [sum_biUnion hd]
  exact e

theorem prune (ha : 0 < a) (hm : ∀ t ∈ s, 0 ≤ m t)
    (hw : ∀ t ∈ s, (X.active t \ P).card ≤ w) (hp : P.card + a*w ≤ d) :
    ∃ g ⊆ s, X.Compact P g ((1+(l+1)^(2*d))^(w+1)) ∧
      (a : ℝ) * (∑ t ∈ s \ g, m t) ≤ w * ∑ t ∈ s, m t := by
  induction w generalizing s P with
  | zero =>
    refine ⟨s,Subset.rfl,leaf ?_ (by omega),by simp⟩
    intro t ht
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw t ht)))
  | succ w ih =>
    obtain ⟨z,hz,hl,C,hc,hs⟩ := X.partition P s m ha
    let Z := fun i => z.filter fun t => C t = i
    let N := 1+(l+1)^(2*d)
    have sub : ∀ i, Z i ⊆ s := fun _ => (filter_subset ..).trans hz
    have child : ∀ i, ∃ g ⊆ Z i, X.Compact P g (N^(w+1)) ∧
        (a : ℝ) * (∑ t ∈ Z i \ g, m t) ≤ w * ∑ t ∈ Z i, m t := by
      intro i
      obtain ⟨Q,hq,hq',hq''⟩ := cover (X := X) (P := P) (s := Z i)
        (fun t ht => hw _ (sub i ht)) (hs i)
      rw [Nat.mul_succ] at hp
      obtain ⟨g,hg,e,h⟩ := ih (fun t ht => hm t (sub i ht)) hq'' (by omega)
      exact ⟨g,hg,e.project hq,h⟩
    choose G hg he hb using child
    have hg' : (z.image C).biUnion G ⊆ s :=
      biUnion_subset_iff_forall_subset.mpr fun i _ => (hg i).trans (sub i)
    refine ⟨_,hg',?_,?_⟩
    · rw [Nat.pow_succ']
      exact combine G (z.image C) (fun i _ j _ hij => (hc i j hij).sub (hg i) (hg j))
        (fun i _ => he i) (by omega)
    · have e := merge_loss C G hg hb
      have hle : ∑ t ∈ z, m t ≤ ∑ t ∈ s, m t :=
        sum_le_sum_of_subset_of_nonneg hz (fun t ht _ => hm t ht)
      rw [sum_sdiff_eq_sub hg',mul_sub,Nat.cast_succ,add_mul,one_mul]
      rw [sum_sdiff_eq_sub hz,mul_sub] at hl
      exact le_trans (by linarith only [hl,e] :
        _ ≤ (w : ℝ) * (∑ t ∈ z, m t) + ∑ t ∈ s, m t)
        (add_le_add_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) _)

theorem ordered_records : OrderedRecords := by
  intro V l a w X s m ha hm hw ht
  obtain ⟨g,hg,⟨z,hz,e,hc⟩,hl⟩ := prune (P := ∅) (d := a*w) ha hm
    (X := X) (w := w) (by simpa using hw) (by simp)
  obtain ⟨f,hf,hz'⟩ := ht z (hz.trans hg) hc
  have h : (⊤,⊥) ∈ X.rel ∅ z := ⟨f,hf,hz',fun _ i => ⟨bot_le,le_top⟩⟩
  rw [e] at h
  obtain ⟨F,hF,hu,_⟩ := h
  exact ⟨g,hg,⟨F,hF,hu⟩,hl⟩

end VASS.Linear.Records
