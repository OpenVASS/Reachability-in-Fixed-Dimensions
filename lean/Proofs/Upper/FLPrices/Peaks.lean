import Statements.SiteDivision
import Proofs.Upper.PriceIntervals.Charge

/-! In a fixed residue class, separated prices assign the selected
readings to different pieces of the subdivision on every tested site. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Travel Travel.Pricing Span
open scoped Classical

variable {d : ℕ} {I J K O : Type} {X : Pricing.Track d I J K O} {G H : Layout O}
  {s : Span} {U R : Finset O} {S : Finset ℕ} {t : ℕ → ℕ}

theorem rounding_keeps_separation {x y u v θ : ℝ} (hθ : θ ≤ 1)
    (h₁ : |u-x| ≤ θ) (h₂ : |v-y| ≤ θ) (h : 4 ≤ y-x) : 1 < v-u := by
  have hu := (abs_le.mp h₁).2
  have hv := (abs_le.mp h₂).1
  linarith

theorem separated_peaks (h : Division X G H s U 1) (hR : R ⊆ U)
    (ht : ∀ a ∈ S, t a ∈ s.times)
    (hsep : ∀ i ∈ R, ∀ a ∈ S, ∀ b ∈ S, a+3 ≤ b → 1 < X.rate i (t b) - X.rate i (t a)) :
    (∑ a ∈ S, ∑ i ∈ R, (X (t a)).input i) ≤ 3 * H.sum s U := by
  have single (i : O) (hi : i ∈ R) :
      (∑ a ∈ S, (X (t a)).input i) ≤ 3 * s.fee (H.cut i) (H.peak i) := by
    let z := H.cut i
    let cl (a : ℕ) : Fin 3 := ⟨a%3, by omega⟩
    let pick (a : ℕ) : Span :=
      if ha : a ∈ S then (Span.exists_block z (ht a ha)).choose else s
    have chosen (a) (ha : a ∈ S) : s.block z (pick a) ∧ t a ∈ (pick a).times := by
      simpa only [pick, dif_pos ha] using (Span.exists_block z (ht a ha)).choose_spec
    have fee_class (c : Fin 3) :
        (∑ a ∈ S.filter (fun a => cl a = c), (X (t a)).input i) ≤
          s.fee z (H.peak i) := by
      let A := S.filter (fun a => cl a = c)
      have hinj : Set.InjOn pick A := by
        have distinct (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) : pick a ≠ pick b := by
          have ha' := mem_filter.mp ha
          have hb' := mem_filter.mp hb
          have hmod : a%3 = b%3 := congrArg Fin.val (ha'.2.trans hb'.2.symm)
          intro he
          have hpart := (chosen a ha'.1).1.2.2.1
          have hSame := hpart.eq (he.symm ▸ (chosen b hb'.1).2) (chosen a ha'.1).2
          exact (not_lt_of_ge (h.calm i (hR hi) _ (ht b hb'.1) _ (ht a ha'.1) hSame))
            (hsep i hi a ha'.1 b hb'.1 (by omega))
        intro a ha b hb he
        rcases lt_trichotomy a b with hab | hab | hab
        · exact (distinct a b ha hb hab he).elim
        · exact hab
        · exact (distinct b a hb ha hab he.symm).elim
      calc
        _ ≤ ∑ a ∈ A, H.peak i (pick a).lo := by
          refine sum_le_sum fun a ha => ?_
          have hc := chosen a (mem_filter.mp ha).1
          have hEq := hc.1.2.2.1.eq hc.2 hc.1.1.lo_mem
          have ht' := (mem_times.mp hc.2)
          have hspan := hc.1.2.1
          have hsteady := h.regular.steady i (hR hi)
          have hSame : H.peak i (pick a).lo = H.peak i (t a) := by
            have hloc : ∀ j, (pick a).lo ≤ j → j ≤ t a → H.peak i (pick a).lo = H.peak i j := by
              intro j hj
              induction j, hj using Nat.le_induction with
              | base => exact fun _ => rfl
              | succ j hj ih =>
                intro hk
                have hjt : j < t a := by omega
                have hs : j ∈ s.links := mem_links.mpr ⟨hspan.1.trans hj, by
                  have := hspan.2
                  omega⟩
                exact (ih (by omega)).trans (hsteady j hs
                  (Span.of_label_eq hEq.symm hj hjt))
            exact hloc _ ht'.1 le_rfl
          exact (h.left i (hR hi) _ (ht a (mem_filter.mp ha).1)).trans_eq hSame.symm
        _ = ∑ p ∈ A.image pick, H.peak i p.lo :=
          (sum_image (f := fun p : Span => H.peak i p.lo) hinj).symm
        _ ≤ s.fee z (H.peak i) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
            exact mem_parts.mpr (chosen a (mem_filter.mp ha).1).1
          · intro p hp _
            have hr := mem_parts.mp hp
            exact h.regular.nonneg i (hR hi) _ (hr.2.1.times hr.1.lo_mem)
    calc
      _ = ∑ c : Fin 3, ∑ a ∈ S.filter (fun a => cl a = c), (X (t a)).input i :=
        (sum_fiberwise_of_maps_to (fun a ha => mem_univ (cl a)) _).symm
      _ ≤ ∑ _c : Fin 3, s.fee (H.cut i) (H.peak i) := sum_le_sum fun c _ => fee_class c
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∑ i ∈ R, ∑ a ∈ S, (X (t a)).input i := sum_comm
    _ ≤ ∑ i ∈ R, 3 * s.fee (H.cut i) (H.peak i) := sum_le_sum fun i hi => single i hi
    _ ≤ 3 * H.sum s U := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg hR fun i hi _ =>
        s.fee_nonneg (H.cut i) (h.regular.nonneg i hi)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
