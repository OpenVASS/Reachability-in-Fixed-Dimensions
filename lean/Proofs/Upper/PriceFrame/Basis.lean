import Statements.PriceFrame
import Proofs.Upper.TreeExtension.Theorem

namespace VASS.Linear

open Matrix Finset

variable {I : Type} {B n M : ℕ} {v s : I → ℤ} {g f : I → I → ℤ}
  {x y h : I → ℝ} {P : (I → ℤ) → Prop} {r : ℝ}

namespace Frame

def rows (g : I → I → ℤ) := Submodule.span ℝ (Set.range fun i => liftVec (g i))

variable [Fintype I]

theorem choose_rows (hP : P 0) :
    ∃ g : I → I → ℤ, (∀ i, P (g i)) ∧ ∀ v, P v → liftVec v ∈ rows g := by
  classical
  let T : Set (I → ℝ) := {y | ∃ v, P v ∧ liftVec v = y}
  obtain ⟨S,hs,he,hi⟩ := exists_linearIndependent ℝ T
  haveI := hi.finite
  letI := Fintype.ofFinite S
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [Module.finrank_pi] using hi.fintype_card_le_finrank : Fintype.card ↥S ≤ Fintype.card I)
  choose u hu hv using (show ∀ x : S, ∃ v, P v ∧ liftVec v = x.val from fun x => hs x.property)
  let g := Function.extend e u (fun _ => 0)
  refine ⟨g,fun i => ?_,fun v h => ?_⟩
  · by_cases hex : ∃ x, e x = i
    · obtain ⟨x,rfl⟩ := hex
      rw [show g (e x) = _ from e.injective.extend_apply u _ x]
      exact hu x
    · rw [show g i = 0 from Function.extend_apply' u (fun _ => 0) i hex]
      exact hP
  · have hsub : Submodule.span ℝ S ≤ rows g := by
      apply Submodule.span_mono
      intro x hx
      let a : S := ⟨x,hx⟩
      exact ⟨e a,by dsimp only; rw [show g (e a) = _ from e.injective.extend_apply u _ a];exact hv a⟩
    rw [he] at hsub
    exact hsub (Submodule.subset_span (show liftVec v ∈ T from ⟨v,h,rfl⟩))

theorem represent (hy : y ∈ rows g) : ∃ x, ∀ i, evaluate (fun j => g j i) x = y i := by
  obtain ⟨x,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  refine ⟨x,fun i => ?_⟩
  rw [Finset.sum_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem use_rows (hx : x ∈ rows g) (hy : ∀ i, evaluate (g i) y = 0) : x ⬝ᵥ y = 0 := by
  obtain ⟨a,ha⟩ := represent hx
  have he := Tree.interchange g a y
  have hf (i) : evaluate (Tree.transpose g i) a = x i := ha i
  simp only [hy,mul_zero,sum_const_zero,hf] at he
  exact he.symm

theorem dot_lift (s v : I → ℤ) : evaluate s (liftVec v) = (dot s v : ℝ) := by
  simp [evaluate,liftVec,dot]

theorem dot_flip (s v : I → ℤ) : dot s v = dot v s :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem rows_orthogonal (hx : liftVec v ∈ rows g) (hy : ∀ i, dot s (g i) = 0) : dot s v = 0 := by
  have he : evaluate v (liftVec s) = 0 :=
    use_rows hx (y:=liftVec s) (fun i => by rw [dot_lift,dot_flip,hy,Int.cast_zero])
  rw [dot_lift,dot_flip] at he
  exact_mod_cast he

end Frame
end VASS.Linear
