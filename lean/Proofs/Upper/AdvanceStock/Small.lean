import Proofs.Upper.AdvanceStock.Combine

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}
variable {E : ℕ}

theorem gainBound.lower (k B : ℕ) : B+2 ≤ gainBound k B := by
  rw [gainBound,pow_succ']
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem gainBound.le (he : gainBound k B ≤ E) (ha : 0 ≤ α)
    (hp : 1 ≤ ((B : ℝ)+2)^k * α) : (B : ℝ) ≤ E * α := by
  have he' : ((B : ℝ)+2) * ((B : ℝ)+2)^k ≤ E := by
    rw [gainBound,pow_succ'] at he
    exact_mod_cast he
  apply le_trans _ (mul_le_mul_of_nonneg_right he' ha)
  rw [mul_assoc]
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right (by positivity) hp)

namespace SmallPlan

theorem paid (h : SmallPlan T B x p) : Paid T x p := by
  intro u hu i hi
  obtain ⟨n,_,he⟩ := h.height u hu i hi
  exact he.symm ▸ Nat.cast_nonneg _

theorem height_le (h : SmallPlan T B x p) (hu : u <+: p) (hi : i ∈ T) :
    x i + u.sum i ≤ B := by
  obtain ⟨n,hn,he⟩ := h.height u hu i hi
  rw [he]
  exact Nat.cast_le.mpr hn

theorem gap (h : SmallPlan T B x p) (hu : u <+: p) (hi : i ∈ T)
    (hp : 0 < x i + u.sum i) : 1 ≤ x i + u.sum i := by
  obtain ⟨n,_,he⟩ := h.height u hu i hi
  rw [he] at hp ⊢
  exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hp))

theorem nonzero (h : SmallPlan T B x p) (hi : i ∈ T) (hp : x i ≠ 0) :
    1 ≤ mass T x := by
  have he : 0 < x i := lt_of_le_of_ne (h.paid.start hi) hp.symm
  have h' := h.gap List.nil_prefix hi (by simpa using he)
  exact (show 1 ≤ x i by simpa using h').trans (le_mass hi (fun _ hm => h.paid.start hm))

theorem shift (h : SmallPlan T B x p) (he : gainBound T.card B ≤ E)
    (ha : Assigned f C cs p) (hu : Greedy.Uses f S cs) (hd : Greedy.Complete f S T.card ds) :
    ∃ r t, Advance f C T 0 x cs ds p r t ∧ CoversCuts T E x p r := by
  by_cases hx : ∀ i ∈ T, x i = 0
  · have hp : Paid T 0 p := h.paid.mono fun i hi => (hx i hi).le
    have hz : Separated T p := by
      intro u hu i hi he
      simpa only [hx i hi,zero_add] using h.gap hu hi (by rwa [hx i hi,zero_add])
    obtain ⟨r,t,ht,hg⟩ := advance_support _ _ _ _ _ _ _ _ hu hd ha hp hz (fun i _ => h.cost i)
    have hh : Advance f C T 0 x cs ds p r t :=
      {ht with tail := ht.tail.mono (by intro i hi; simp [hx i hi])}
    refine ⟨r,t,hh,fun u h' i hi => ?_⟩
    have hm : mass T x = 0 := Finset.sum_eq_zero hx
    rw [hm,add_zero]
    by_cases h₁ : 0 < u.sum i
    · exact (h.height_le h' hi).trans (gainBound.le he (ht.gain hi) (hg _ h' i hi h₁))
    rw [hx i hi,zero_add]
    exact (le_of_not_gt h₁).trans (mul_nonneg (Nat.cast_nonneg _) (ht.gain hi))
  push Not at hx
  obtain ⟨i,hi,hx⟩ := hx
  have hm := h.nonzero hi hx
  refine ⟨_,_,Advance.idle ha h.paid (fun _ _ => le_rfl) ds,fun u h' j hj => ?_⟩
  have hB : B ≤ E := (Nat.le_add_right ..).trans ((gainBound.lower ..).trans he)
  apply (h.height_le h' hj).trans ((Nat.cast_le.mpr hB).trans ?_)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by simpa)

end SmallPlan
end VASS.Linear.Ledger
