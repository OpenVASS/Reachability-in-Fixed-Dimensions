import Proofs.Upper.Lattice.Coordinates

/-! Matching the selected rows suffices on the rational column space. -/

namespace VASS.Linear

variable {I J : Type} {h : ℕ} {A : J → I → ℤ} {w : J → ℤ}

theorem inSpace_iff [Fintype I] :
    InSpace A w ↔ ∃ a : I → ℚ, ∀ j, ∑ i, a i * (A j i : ℚ) = (w j : ℚ) := by
  unfold InSpace columnSpace
  rw [Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro a
  rw [funext_iff]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

namespace Lattice

variable {B : J → Fin h → ℤ} {r : Fin h → J}

theorem independent (hp : 0 < modulus B r) (v : Fin h → ℚ)
    (he : ∀ k, ∑ i, v i * (B (r k) i : ℚ) = 0) : ∀ i, v i = 0 := by
  have hn : (square B r id).det ≠ 0 := Int.natAbs_pos.mp hp
  have hm : ((Int.castRingHom ℚ).mapMatrix (square B r id)).det ≠ 0 := by
    rw [← RingHom.map_det]
    change ((square B r id).det : ℚ) ≠ 0
    exact_mod_cast hn
  exact Minor.independent hm v he

theorem extend (hp : 0 < modulus B r) (hs : InSpace B w)
    (v : Fin h → ℤ) (he : ∀ k, ∑ i, B (r k) i * v i = w (r k)) :
    ∀ j, ∑ i, B j i * v i = w j := by
  obtain ⟨a,ha⟩ := inSpace_iff.mp hs
  have hz : ∀ i, (v i : ℚ) - a i = 0 := by
    apply independent hp
    intro k
    simp only [sub_mul,Finset.sum_sub_distrib,ha,← Int.cast_mul,← Int.cast_sum]
    rw [show ∑ i, v i * B (r k) i = w (r k) from
      (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (he k),sub_self]
  intro j
  have hg := ha j
  simp only [← fun i => sub_eq_zero.mp (hz i)] at hg
  have he' : ∑ i, (B j i : ℚ) * (v i : ℚ) = (w j : ℚ) :=
    (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans hg
  exact_mod_cast he'

end Lattice

theorem lattice_correction : LatticeCorrection := by
  intro J h B r δ W w D hp hb hs hd hw
  exact ⟨Lattice.repair B r w,Lattice.extend hp hs _ (Lattice.selected hd),
    Lattice.bounded hb hd hw⟩

end VASS.Linear
