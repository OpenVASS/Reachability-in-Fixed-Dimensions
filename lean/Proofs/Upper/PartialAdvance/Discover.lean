import Proofs.Upper.PartialAdvance.Step
import Proofs.Upper.PartialAdvance.Phase

/-! Each complete section reaches one more coordinate that started
at zero. The other tested coordinates keep their auxiliary allowance. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Credit

theorem discover (hs : Greedy.Uses f S cs) (ha : Assigned f C cs p)
    (hp : Paid T x p) (hy : ∀ i ∈ T, x i ≤ B)
    (hz : ∀ u, u <+: p → ∀ i ∈ T, x i = 0 → 0 < u.sum i → 1 ≤ u.sum i)
    (he : ∀ i ∈ T, expense p i ≤ B)
    (hd : Greedy.Complete f S n ds) (hr : R ⊆ T) (hn : R.card ≤ n) (hx : ∀ i ∈ R, x i = 0)
    (hb : ∀ i ∈ T, 0 ≤ b i) (hk : ∀ i ∈ T \ R, (B : ℝ)+1 ≤ b i) :
    ∃ r t, Advance f C T b x cs ds p r t ∧
      ∀ u, u <+: p → ∀ i ∈ R, 0 < u.sum i → 1 ≤ (((B : ℝ)+1)+1)^n * r.sum i := by
  induction hd generalizing R b with
  | nil =>
    obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    exact ⟨_,_,Advance.idle ha hp hb [],by simp⟩
  | @cons ds es n hf _ ih =>
    by_cases hu : Touches R p
    · obtain ⟨i,hi,r,t,h,he'⟩ := phase hs hf ha hp
        (fun u hw j hj => hz u hw _ (hr hj) (hx _ hj)) he hr hx hb hk hu
      obtain ⟨h₁,h₂⟩ := next h he' hy hk
      have hn' : (R.erase i).card ≤ n := by
        have := Finset.card_erase_add_one hi
        omega
      obtain ⟨r',t',hg,hg'⟩ := ih ((Finset.erase_subset _ _).trans hr) hn'
        (fun j hj => hx j (Finset.mem_erase.mp hj).2) h₁ h₂
      obtain ⟨r'',t'',ht,ht'⟩ := step h hg (le_add_of_nonneg_left (Nat.cast_nonneg _)) n
      refine ⟨_,_,ht,fun u hw j hj hv => ht' j (hr hj) (hx _ hj) ?_⟩
      by_cases hj' : j = i
      · exact .inl (hj'.symm ▸ he')
      exact .inr (hg' u hw _ (Finset.mem_erase.mpr ⟨hj',hj⟩) hv)
    exact ⟨_,_,Advance.idle ha hp hb _,fun u hw j hj hv => (hu ⟨u,hw,j,hj,hv⟩).elim⟩

theorem lending_nonneg (T R : Finset (Fin d)) (x : Stock d)
    (hh : ∀ i ∈ T, 0 ≤ x i) : ∀ i ∈ T, 0 ≤ ((E : ℝ) • lending T R x) i := by
  intro i hi
  apply mul_nonneg (Nat.cast_nonneg _)
  unfold lending
  split
  · exact hh _ hi
  exact le_rfl

theorem small (h : SmallPlan T B x p) (he : gainBound T.card B ≤ E)
    (ha : Assigned f C cs p) (hu : Greedy.Uses f S cs) (hd : Greedy.Complete f S T.card ds)
    (hr : R ⊆ T) :
    ∃ r t, Advance f C T ((E : ℝ) • lending T R x) x cs ds p r t ∧ CoversCuts R E x p r := by
  classical
  have hb := lending_nonneg (E := E) T R x (fun _ hi => h.paid.start hi)
  have hB := (gainBound.lower ..).trans he
  by_cases hx : ∀ i ∈ R, x i = 0
  · let D := T.filter (fun i => x i = 0)
    have hD : D ⊆ T := Finset.filter_subset _ _
    have hz : ∀ u, u <+: p → ∀ i ∈ T, x i = 0 → 0 < u.sum i → 1 ≤ u.sum i := by
      intro u hv i hi he hl
      simpa only [he,zero_add] using h.gap hv hi (by rwa [he,zero_add])
    have hk (i) (hi : i ∈ T \ D) : (B : ℝ)+1 ≤ ((E : ℝ) • lending T R x) i := by
      obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hi
      have h₀ : x i ≠ 0 := fun h' => hj (Finset.mem_filter.mpr ⟨hi,h'⟩)
      have ht : i ∈ T \ R := Finset.mem_sdiff.mpr ⟨hi,fun h' => h₀ (hx _ h')⟩
      have h₁ := lt_of_le_of_ne (h.paid.start hi) h₀.symm
      have h₂ : 1 ≤ x i := by simpa using h.gap List.nil_prefix hi (by simpa using h₁)
      simp only [Pi.smul_apply,smul_eq_mul,lending,if_pos ht]
      exact (show (B : ℝ)+1 ≤ E by exact_mod_cast (show B+1 ≤ E by omega)).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) h₂)
    have hy : ∀ i ∈ T, x i ≤ B := fun i hi => by simpa using h.height_le List.nil_prefix hi
    obtain ⟨r,t,ht,hg⟩ := discover hu ha h.paid hy hz (fun i _ => h.cost i)
      hd hD (Finset.card_le_card hD) (fun _ hi => (Finset.mem_filter.mp hi).2) hb hk
    rw [show (B : ℝ)+1+1 = B+2 by ring] at hg
    refine ⟨r,t,ht,fun u h' i hi => ?_⟩
    have hm : mass R x = 0 := Finset.sum_eq_zero hx
    have hi' : i ∈ D := Finset.mem_filter.mpr ⟨hr hi,hx _ hi⟩
    have hv := gain ht (hr hi) (hx _ hi)
    rw [hm,add_zero]
    by_cases h₁ : 0 < u.sum i
    · exact (h.height_le h' (hr hi)).trans (gainBound.le he hv (hg _ h' i hi' h₁))
    rw [hx i hi,zero_add]
    exact (le_of_not_gt h₁).trans (mul_nonneg (Nat.cast_nonneg _) hv)
  push Not at hx
  obtain ⟨i,hi,hx⟩ := hx
  have hr' : SmallPlan R B x p := ⟨fun u hv i hj => h.height u hv _ (hr hj),h.cost⟩
  have hm := hr'.nonzero hi hx
  refine ⟨_,_,Advance.idle ha h.paid hb ds,fun u h' j hj => ?_⟩
  apply (hr'.height_le h' hj).trans ((Nat.cast_le.mpr (show B ≤ E by omega)).trans ?_)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by simpa)

end Credit
end VASS.Linear.Ledger
