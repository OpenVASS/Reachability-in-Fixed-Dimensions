import Proofs.Upper.LinearMargin.Ratios
import Statements.LinearMargin

/-! The affine reduction of the inventory is linear in the actual
displacement norm. Individual stocks can be arbitrarily larger. -/

namespace VASS.Ordinary.Raw.Interior

open Chain Reversible Rounding Linear

variable {d k b m q D M L N B R H U Z : ℕ} {J : Journey d} {G : List (Arc d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {p : Raw.Price d} {P : Sheet d} {x y : Stocking d}

def expansion (k : ℕ) := coefficientFactor k k (k*k)

theorem factor_le {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hm : M ≤ k*k) :
    coefficientFactor i j M ≤ expansion k := by
  have he : i+2*j ≤ k+2*k := by omega
  exact Nat.mul_le_mul hj (Nat.mul_le_mul he (box_mono he hj hm))

omit [Fintype I] in
theorem fits_values (hc : Catalogue G C) (hl : G.length ≤ L) (hv : BoundUpdates G L) :
    Fits (L*L) (values C) := by
  intro j i
  obtain ⟨_,hw⟩ := (hc.simple i).1
  exact (effect_bound hw.subset j L (fun _ hm => hv _ hm j)).trans
    (Nat.mul_le_mul_right _ ((hc.simple i).length_le.trans hl))

theorem start_counts (s : Schedule J k b) (hd : d ≤ k)
    {n : Fin s.count → ℕ} (hn : Balance s.cycles s.path J.start J.finish n)
    (hL : 0 < L) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L) (hk : L ≤ k) :
    ∃ u, Balance s.cycles s.path J.start J.finish u ∧
      Bounded ((distance J + k*k)*expansion k) u := by
  have hf := fits_values s.catalogue hl hv
  have he : SmallReadings (distance J + k*k) (values s.cycles) n := by
    intro j
    rw [read_values]
    have h₁ := hn j
    have h₂ : ((J.finish.stock j : ℤ) - J.start.stock j).natAbs ≤ distance J :=
      Finset.le_sup (f := fun i => ((J.finish.stock i : ℤ) - J.start.stock i).natAbs)
        (Finset.mem_univ j)
    have h₃ := (effect_bound s.walk.subset j k (fun _ ha => s.updates _ ha j)).trans
      (Nat.mul_le_mul_right _ s.path_size)
    omega
  obtain ⟨u,_,hu,hb⟩ := linear_rhs hf (Nat.mul_pos hL hL) he
  rw [Fintype.card_fin,Fintype.card_fin] at hb
  refine ⟨u,fun i => ?_,hb.mono (Nat.mul_le_mul_left _ ?_)⟩
  · rw [← read_values,hu,read_values]
    exact hn i
  · exact factor_le s.number hd (Nat.mul_le_mul hk hk)

end VASS.Ordinary.Raw.Interior
