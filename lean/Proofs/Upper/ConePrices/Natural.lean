import Statements.ConePrices
import Proofs.Upper.RealRays.Theorem
import Proofs.Upper.Box.Slacks

namespace VASS.Linear

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y z : I → ℝ} {w : I ⊕ I → ℝ} {v : I → ℕ} {s : I → ℤ} {t : ℝ}

/-- Project integral generators of the kernel with one nonnegative
slack per inequality. The variables themselves are bounded as well. -/
theorem natural_weak (hm : 1 ≤ M) (ha : Fits M A) (hx : 0 ≤ x)
    (he : ∀ j, 0 ≤ evaluate (A j) x) :
    Conic (NaturalWeak A (box (Fintype.card I + Fintype.card J) (Fintype.card J) M)) x := by
  classical
  let f := Sum.elim x (fun j => evaluate (A j) x)
  have hf : RealKernel (slacks A) f := by
    refine ⟨Sum.rec hx he,?_⟩
    intro j
    simp [evaluate,f,Fintype.sum_sum_type,slacks,ite_mul]
  have hs : Fits M (slacks A) := by
    rintro j (i|i)
    · exact ha j i
    simp only [slacks,Sum.elim_inr]
    split <;> simp [hm]
  have hc := (real_rays _ _ _ hs).mp hf
  let B := box (Fintype.card I + Fintype.card J) (Fintype.card J) M
  apply hc.induction (Q := fun u => Conic (NaturalWeak A B) (fun i => u (.inl i)))
    (Conic.zero _)
  rintro _ y a ⟨v,hv,hb,_,rfl⟩ hy hh
  rw [Fintype.card_sum] at hb
  have h : NaturalWeak A B (fun i => (v (.inl i) : ℝ)) := by
    refine ⟨fun i => v (.inl i),fun i => hb (.inl i),fun j => ?_,rfl⟩
    rw [sub_eq_zero.mp ((read_slacks A j v).symm.trans (hv j))]
    exact Int.natCast_nonneg _
  exact ((Conic.single h).scale hh).add hy

end VASS.Linear
