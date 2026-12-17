import Statements.GapReserve
import Proofs.Upper.FaceGrowth.Section
import Proofs.Upper.OmitTests.Safe

/-! Read the largest remaining level. If one of the retained stocks
exceeds it, omit that test and continue with one fewer level. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L u t n m : ℕ} {A B : ℝ} {b : Stock d}


namespace Reserve

theorem band (x : Stock d) (T R : Finset (Fin d)) (hm : 1 ≤ m) (ha : 0 ≤ A)
    (ho : ∀ i ∈ T \ R, (m : ℝ)^(R.card+1) * A ≤ x i) :
    ∃ S ⊆ R, ∃ B, A ≤ B ∧ (∀ i ∈ S, x i ≤ B) ∧
      ∀ i ∈ T \ S, (m : ℝ) * B ≤ x i := by
  let B := (m : ℝ)^R.card * A
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : A ≤ B := le_mul_of_one_le_left ha (one_le_pow₀ hm')
  have hl (i) (hi : i ∈ T \ R) : (m : ℝ) * B ≤ x i := by
    rw [show (m : ℝ) * B = (m : ℝ)^(R.card+1) * A by rw [pow_succ'];exact (mul_assoc ..).symm]
    exact ho _ hi
  by_cases h : ∀ i ∈ R, x i ≤ B
  · exact ⟨R,Finset.Subset.refl _,B,hb,h,hl⟩
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have ho' (i) (hi : i ∈ T \ R.erase j) :
      (m : ℝ)^((R.erase j).card+1) * A ≤ x i := by
    rw [Finset.card_erase_add_one hj]
    by_cases he : i = j
    · subst i;exact hj'.le
    obtain ⟨hi,hR⟩ := Finset.mem_sdiff.mp hi
    have hi' : i ∈ T \ R := Finset.mem_sdiff.mpr
      ⟨hi,fun hh => hR (Finset.mem_erase.mpr ⟨he,hh⟩)⟩
    exact (le_mul_of_one_le_left (ha.trans hb) hm').trans (hl i hi')
  obtain ⟨S,hs,e⟩ := band x T (R.erase j) hm ha ho'
  exact ⟨S,hs.trans (Finset.erase_subset ..),e⟩
termination_by R.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset hj)

theorem split (hs : SmallSpace H L) (hR : S ⊆ T) (hx : x ∈ silentSpace H W)
    (hp : Paid T x p) (hb : 0 ≤ B) (hi : ∀ i ∈ S, x i ≤ B)
    (ho : ∀ i ∈ T \ S, ((2 * Shift.cost d L 1 + 1 : ℕ) : ℝ) * B ≤ x i) :
    ∃ b ∈ silentSpace (silentSpace H W) S, ∀ i ∈ T \ S,
      x i ≤ 4 * b i ∧ x i ≤ 4 * (x i - b i) := by
  obtain ⟨z,hz,he,hz'⟩ := small_section hs hx hb
    (fun i h => by rw [abs_of_nonneg (hp.start (hR h))];exact hi i h)
  have hd : x-z ∈ silentSpace (silentSpace H W) S :=
    ⟨Submodule.sub_mem _ hx hz,fun i h => sub_eq_zero.mpr (he i h)⟩
  refine ⟨(2 : ℝ)⁻¹ • (x-z),Submodule.smul_mem _ _ hd,?_⟩
  intro i h
  have hh := ho i h
  push_cast at hh
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  constructor <;> linarith only [hb,hh,hz' i,le_abs_self (z i),neg_le_abs (z i)]

theorem held (hu : 1 ≤ u) (hx : x ∈ K) (hp : Paid T x p)
    (hb : b ∈ silentSpace K S)
    (ho : ∀ i ∈ T \ S, ((4*u : ℕ) : ℝ)*travel T p ≤ x i)
    (h : ∀ i ∈ T \ S, x i ≤ 4 * b i ∧ x i ≤ 4 * (x i - b i)) :
    Held K T S (4*u) x p b := by
  have ht : (4 : ℝ) ≤ ((4*u : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 4*u by omega)
  have hv := mul_le_mul_of_nonneg_right ht (travel_nonneg T p)
  have hf : FreeOrder (T \ S) (x-b) p := by
    apply FreeOrder.of_expense
    intro i hi
    apply (le_travel (Finset.mem_sdiff.mp hi).1 p).trans
    rw [Pi.sub_apply]
    linarith only [hv,ho _ hi,(h i hi).2]
  refine ⟨hb,K.sub_mem hx hb.1,fun _ hi => (ho _ hi).trans (h _ hi).1,
    fun _ hi => (ho _ hi).trans (h _ hi).2,?_,hf⟩
  intro v hv i hi
  by_cases hm : i ∈ S
  · rw [Pi.sub_apply,hb.2 i hm,sub_zero]
    exact hp _ hv i hi
  exact hf.paid _ hv i (Finset.mem_sdiff.mpr ⟨hi,hm⟩)

end Reserve
end VASS.Ordinary.Raw.Terminal.Redemption
