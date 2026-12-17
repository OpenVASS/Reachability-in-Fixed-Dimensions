import Proofs.Upper.Axes.Insert
import Proofs.Upper.Farkas.Bound
import Proofs.Upper.Gains.Alternative

/-! Two uses of an edge-covering tour. For a gain amplify the
inventory above the cost of the tour. For an exact direction request
a corrected inventory before scaling the tour by the same multiplier. -/

namespace VASS.Ordinary

open Bounds

theorem Tour.elementary_size : Within Price.family Tour.size :=
  Price.basic.mul (((Within.const 2).mul Price.basic).add (.const 1))

theorem closed_gain : ClosedGain := by
  obtain ⟨c,hc⟩ := bounded_alternative
  have hs := Tour.elementary_size
  have hu := hs.mul ((Within.const 2).pow Price.basic)
  obtain ⟨k,hk⟩ := hs.add ((hu.add (.const 1)).mul (Price.basic.elementary c))
  refine ⟨k,?_⟩
  rintro d A h p hp rev S ⟨cs,hcs⟩
  rcases hc A rev S with ⟨ds,hds,hl⟩|⟨f,hf,_⟩
  · obtain ⟨w,hw,he⟩ := Tour.exists_short h hp
    let N := Tour.size A.size * 2^A.size
    obtain ⟨v,hv,hv',e⟩ := hw.amplify ds hds.1 (N+1)
    refine ⟨v,hv.1,hv'.le.trans ((Nat.add_le_add he (Nat.mul_le_mul_left _ hl)).trans
      (hk _)),fun i hi => ?_⟩
    have h₀ : (effect w i).natAbs ≤ N := hw.edge_bound he i
    have h₁ := hds.2 i hi
    have h₂ := mul_le_mul_of_nonneg_left
      (show (1 : ℤ) ≤ oriented rev (effect ds.flatten i) from h₁)
      (Int.natCast_nonneg (N+1))
    rw [mul_one] at h₂
    rw [e]
    cases rev <;> simp only [oriented,Bool.false_eq_true,↓reduceIte,mul_neg] at h₂ ⊢ <;> omega
  exact (hcs.excludes ⟨f,hf⟩).elim

theorem closed_direction : ClosedDirection := by
  obtain ⟨c,hc⟩ := correction_bound
  have hs := Price.basic
  have ht := Tour.elementary_size
  have hu := (hs.add (hs.add (ht.mul ((Within.const 2).pow hs)))).elementary c
  obtain ⟨k,hk⟩ := ((hu.mul ht).add hu).pair hu
  refine ⟨k,?_⟩
  intro d A h hn p hp B b hb L
  obtain ⟨w,hw,he⟩ := Tour.exists_short h hp
  let s := A.size+B
  have hz : A.size ≤ s := Nat.le_add_right _ _
  have hl : w.length ≤ Tour.size s := he.trans (Tour.size_mono hz)
  let T := s + Tour.size s * 2^s
  have hm (i) : (b i - effect w i).natAbs ≤ T := by
    have hv : B ≤ s := Nat.le_add_left _ _
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add ((hb i).trans hv)
      ((hw.edge_bound he i).trans (Nat.mul_le_mul (Tour.size_mono hz)
        (Nat.pow_le_pow_right (by decide) hz))))
  rcases hc A T (fun i => b i - effect w i) hm with ⟨cs,t,hr,hl',ht'⟩|⟨f,hf,_⟩
  · have hs' := elementary_mono c (Nat.add_le_add_right hz T)
    obtain ⟨r,hv,e,hg⟩ := (hw.copy hr.1).insert_all cs hr.2.1
    refine ⟨r,t,hv.1,?_,hr.1,ht'.trans (hs'.trans (hk s).2),fun i => ?_⟩
    · rw [e,copies_length]
      exact (Nat.add_le_add (Nat.mul_le_mul (ht'.trans hs') hl)
        (hl'.trans hs')).trans (hk s).1
    · rw [hg,effect_copies,hr.2.2,mul_sub]
      omega
  exact (hn hf.priced).elim

end VASS.Ordinary
