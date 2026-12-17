import Proofs.Upper.Depth.Common
import Proofs.Upper.Depth.Pay

/-! Appendix A.1, including truncation of the starting stocks. -/

namespace VASS.Ordinary.Depth

theorem access : Access := by
  intro d G Q V A hb x y w h hp L x' hx ht
  obtain ⟨u,z,hu,hq,hl,ha⟩ := common (A := A) (x' := x) hb d Finset.univ
    (by simp) h hp rfl (by simp)
  have hf (i) : x.stock i ≤ x'.stock i ∨ A+V*u.length ≤ x'.stock i := by
    rcases min_le_iff.mp (ht i) with e|e
    · exact Or.inl e
    exact Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_left V hl) A).trans e)
  obtain ⟨z',hz,hc,he⟩ := credit hu hb hx hf
  exact ⟨u,z',hz,hc.trans hq,hl,fun i => (he i).elim ((ha i).trans) id⟩

theorem original {d V A : ℕ} {G : List (Arc d)} {Q : Finset ℕ} {x y : Config d}
    {w : List (Arc d)} (hb : DataBound G Q V) (h : Run G x w y)
    (hp : Separate G x w Finset.univ (peak Q.card V A d)) :
    ∃ u z, Run G x u z ∧ z.pc = y.pc ∧ u.length ≤ length Q.card V A d ∧ Deep A z :=
  access G Q V A hb x y w h hp x rfl (fun _ => min_le_left _ _)

end VASS.Ordinary.Depth
