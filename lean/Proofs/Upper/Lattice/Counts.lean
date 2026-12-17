import Proofs.Upper.Lattice.Basis

/-! Change only the selected counts. Prefixes of the visit list are
one application of the estimate on arbitrary subsets. -/

namespace VASS.Linear

variable {I J : Type} {h δ K : ℕ} {A : J → I → ℤ}

theorem MinorBound.entry (ha : MinorBound A δ) (j : J) (i : I) :
    (A j i).natAbs ≤ δ := by
  have h := ha 1 (fun _ => j) (fun _ => i)
  rw [Matrix.det_fin_one] at h
  exact h

namespace Lattice

open Minor

variable [Fintype I] [DecidableEq I] {c : Fin h → I} {v : Fin h → ℤ}

theorem partial_cost (hc : Function.Injective c) (ha : MinorBound A δ)
    (hv : ∀ i, (v i).natAbs ≤ K) (j : J) (S : Finset I) :
    (∑ i ∈ S, A j i * place c v i).natAbs ≤ h * (δ * K) := by
  let b : I → ℤ := fun i => if i ∈ S then A j i else 0
  have he : ∑ i ∈ S, A j i * place c v i = ∑ i, b i * place c v i := by
    simp only [b,ite_mul,zero_mul,← Finset.sum_filter]
    simp
  rw [he,place_dot hc]
  have hu (k : Fin h) : (b (c k)).natAbs ≤ δ := by
    unfold b
    split
    · exact ha.entry _ _
    · simp
  have ht := sum_abs_le (M := δ * K) (fun k => b (c k)*v k) Finset.univ
    (fun k => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hu k) (hv k))
  simpa only [Finset.card_univ,Fintype.card_fin] using ht

omit [Fintype I] in
theorem available (hc : Function.Injective c) (hv : ∀ i, (v i).natAbs ≤ K)
    {n : I → ℕ} (hn : ∀ i, K ≤ n (c i)) (i : I) :
    0 ≤ (n i : ℤ) + place c v i := by
  by_cases hi : ∃ k, c k = i
  · obtain ⟨k,rfl⟩ := hi
    rw [place_at hc]
    have := hn k
    have := hv k
    omega
  push Not at hi
  rw [place_off hi]
  omega

end Lattice

open Minor

theorem correct_counts : CorrectCounts := by
  classical
  intro I J _ h A r c δ W w n B D K hp ha hs hd hw hn
  have he : (square A r c).det ≠ 0 := Int.natAbs_pos.mp hp
  have hc := square_cols he
  obtain ⟨v,hv,hb⟩ := lattice_correction B r δ W w hp (columns_minor ha) hs hd hw
  let m i := ((n i : ℤ) + place c v i).toNat
  have hcast (i : I) : (m i : ℤ) = n i + place c v i :=
    Int.toNat_of_nonneg (Lattice.available hc hb hn i)
  have diff (i : I) : (m i : ℤ) - n i = place c v i := by rw [hcast];omega
  refine ⟨m,?_,?_,?_,?_⟩
  · intro i hi
    have := diff i
    rw [place_off hi] at this
    omega
  · intro i
    rw [diff]
    exact place_bound hc hb _
  · intro j
    simp only [read,hcast,mul_add,Finset.sum_add_distrib,place_dot hc]
    exact congrArg _ (hv j)
  · intro j S
    simp only [diff]
    exact Lattice.partial_cost hc ha hb j S

end VASS.Linear
