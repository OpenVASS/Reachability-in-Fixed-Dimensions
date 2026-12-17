import Proofs.Upper.Gap.Estimates
import Proofs.Upper.Linear.Directions

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

variable {I H : Type} [Fintype I] [Fintype H] {a : H → I → ℤ} {w : I → ℕ}

/-- Keep the exact right side while paying every large column a
common amount. Only the entry threshold T may use a bound on all
possible gaps. The new solution fits the current gap. -/
theorem select (hi : Fintype.card I ≤ N) (hj : Fintype.card H ≤ N)
    (ha : Fits (2^N) a) (hw : SmallReadings (2^(R+N)) a w)
    (hr : 2*extra N ≤ R) (ht : portLimit R < T) :
    ∃ y, (∀ j, Linear.read (a j) y = Linear.read (a j) w) ∧ Bounded (portLimit R) y ∧
      ∀ i, T ≤ w i → 2^(R+N) ≤ y i := by
  classical
  have hh := combined_bound hi hj hr
  obtain ⟨u,hu,he,hb⟩ := linear_rhs ha (Nat.pow_pos (by decide)) hw
  let S := Finset.univ.filter (fun i => T ≤ w i)
  let D := box (Fintype.card I) (Fintype.card H) (2^N)
  have hv : Kernel a (fun i => w i - u i) := by
    intro j
    rw [read_sub _ hu,he,sub_self]
  have hx : ∀ i ∈ S, ∃ v, Kernel a v ∧ (∀ j ∈ (∅ : Set I), v j = 0) ∧
      0 < v i ∧ Bounded D v := by
    intro i hm
    have h₁ := (Finset.mem_filter.mp hm).2
    have h₂ := hb i
    obtain ⟨v,hv,_,hp,hb⟩ := ha.rays.hit _ hv i (by omega)
    exact ⟨v,hv,fun _ e => False.elim e,hp,hb⟩
  obtain ⟨v,hv,_,hp,hl⟩ := assemble S hx
  refine ⟨fun i => u i + 2^(R+N)*v i,fun j => ?_,fun i => ?_,fun i hm => ?_⟩
  · rw [read_add,read_smul,hv j,he j,mul_zero,add_zero]
  · have h := (hl i).trans (Nat.mul_le_mul_right D (Finset.card_le_univ _))
    exact (Nat.add_le_add (hb i) (Nat.mul_le_mul_left _ h)).trans hh
  · have h := hp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hm⟩)
    exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_add_left ..)

end Gap
end VASS.Ordinary.Raw.Chain
