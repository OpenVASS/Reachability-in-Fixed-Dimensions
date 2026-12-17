import Statements.Literal
import Proofs.Upper.Graph.Prices

/-! Bellman potentials from paths with arbitrary initial states.
Adding a uniform lower bound makes each minimization over ℕ. -/

namespace VASS.Ordinary.Raw.Price

open Journey Chain
variable {d L M B D Q R K N i j m n : ℕ} {G H w u v : List (Arc d)}
    {x y z : Config d} {p : Raw.Price d} {a : Arc d} {f : Row d} {J : Journey d}

theorem least (hf : CycleNonnegative G f)
    (hm : ∀ a ∈ G, (pairing f a.change).natAbs ≤ M) (j : ℕ) :
    ∃ b : ℤ, -((G.length*M : ℕ) : ℤ) ≤ b ∧ b ≤ 0 ∧
      (∃ i w, Walk G i w j ∧ cost f w = b) ∧
      ∀ i w, Walk G i w j → b ≤ cost f w := by
  classical
  let Z : ℤ := G.length*M
  let P := fun k : ℕ => ∃ i w, Walk G i w j ∧ cost f w + Z = k
  have h₀ : ∃ k, P k := ⟨G.length*M,j,[],.nil _,by simp [Z]⟩
  obtain ⟨i,w,hw,he⟩ := Nat.find_spec h₀
  have h (r : ℕ) (u : List (Arc d)) (hu : Walk G r u j) : cost f w ≤ cost f u := by
    have h₁ : -Z ≤ cost f u := by
      simpa only [Z,Int.natCast_mul] using hf.loss hu hm
    have h₂ : P (cost f u+Z).toNat :=
      ⟨r,u,hu,by rw [Int.toNat_of_nonneg (by omega)]⟩
    have h₃ := Nat.find_min' h₀ h₂
    omega
  exact ⟨_,hf.loss hw hm,by simpa using h j [] (.nil _),⟨i,w,hw,rfl⟩,h⟩

theorem potentials : Potentials := by
  intro d G f M hf hm
  choose v hv using least hf hm
  refine ⟨⟨f,v⟩,rfl,?_,fun j => ⟨(hv j).1,(hv j).2.1⟩⟩
  intro a ha
  obtain ⟨i,w,hw,he⟩ := (hv a.src).2.2.1
  have h := (hv a.dst).2.2.2 i _ (hw.append (Walk.single ha))
  rw [cost_append,he,cost_cons,cost_nil] at h
  change 0 ≤ pairing f a.change + v a.src - v a.dst
  omega

end VASS.Ordinary.Raw.Price
