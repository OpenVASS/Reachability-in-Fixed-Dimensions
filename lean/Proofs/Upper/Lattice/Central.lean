import Proofs.Upper.Lattice.Parallel

/-! Exact balance and boundary guards from the three discrepancy tests.
The same basis is used throughout the list of visits. -/

namespace VASS.Ordinary

open Linear

variable {d : ℕ} {I : Type} [Fintype I] {A : Fin d → I → ℤ}
    {u v : List (Arc d)} {t : Row d} {D : ℕ}

theorem residual_space (hp : Parallel A u v) (hs : InSpace A (fun j => t j - effect u j))
    (n : I → ℕ) : InSpace A (fun j => t j - (effect v j + read (A j) n)) := by
  have he := (hs.add (parallel_difference A u v hp)).sub (InSpace.inventory A n)
  convert he using 1
  funext j
  omega

theorem residual_mod (he : ∀ j, effect v j ≡ t j [ZMOD (D : ℤ)]) (n : I → ℕ)
    (j : Fin d) :
    (D : ℤ) ∣ t j - (effect v j + read (A j) (fun i => D*n i)) := by
  rw [← sub_sub]
  apply dvd_sub (Int.modEq_iff_dvd.mp (he j))
  apply Finset.dvd_sum
  intro i _
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

omit [Fintype I] in
theorem margin {n m : I → ℕ} {a : I → ℤ} {S : Finset I} {x L : ℤ} {E : ℕ}
    (h : (∑ i ∈ S, a i * ((m i : ℤ) - n i)).natAbs ≤ E)
    (he : L + (E : ℤ) ≤ x + ∑ i ∈ S, a i * (n i : ℤ)) :
    L ≤ x + ∑ i ∈ S, a i * (m i : ℤ) := by
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  omega

theorem central_correction : CentralCorrection := by
  intro d I _ A M ha δ
  obtain ⟨h,r,c,hp,_,hc,hd,_,he⟩ := select_basis A
  have hm : MinorBound A δ := by
    simpa only [Fintype.card_fin] using entry_minors A M ha
  refine ⟨h,r,c,?_,?_⟩
  · exact by simpa using hd
  refine ⟨hc,he,hp,hm h r c,?_⟩
  intro u v t n W K old hu ht hv hw hn
  let w := fun j => t j - (effect v j + read (A j) old)
  have hs : InSpace (columns A c) w := by
    unfold InSpace
    rw [he]
    exact residual_space hu ht old
  obtain ⟨m,ho,hb,hh,hs'⟩ := correct_counts A r c δ W w old hp hm hs
    (residual_mod hv n) hw hn
  refine ⟨m,fun j => ?_,ho,hb,fun j S _ _ => margin (hs' j S)⟩
  rw [hh]
  unfold w
  omega

end VASS.Ordinary
