import Proofs.Upper.SlotRule.Sign
import Statements.LogTraversal

namespace VASS.Ordinary.Raw.Dyadic

open Rounding
variable {d k F m D N r s a b j M U E : ℕ} {G T W w u v : List (Arc d)}
    {x y : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {t : ℕ → ℕ}

theorem one_sign (hg : G.length ≤ k) (hv : BoundUpdates G k)
    (hi : ¬BothSigns G i) (hw : Walk G a w b) : Cushioned i w (k*k) := by
  obtain ⟨f,hf,he⟩ := sign_choice hi
  have hh : ∀ e ∈ G, (pairing f e.change).natAbs ≤ k := by
    intro e h
    rcases hf with rfl|rfl <;> simpa [pairing,Eliminate.unit,ite_mul] using hv _ h i
  rintro u v rfl
  obtain ⟨_,hu,hv'⟩ := hw.cut
  have hm := Nat.mul_le_mul_right k hg
  rcases hf with rfl|rfl
  · have := he.loss hu hh
    rw [cost,Eliminate.pair_unit] at this
    exact .inl (by omega)
  · have := he.loss hv' hh
    simp [cost,pairing,Eliminate.unit,ite_mul] at this
    exact .inr (by omega)

theorem restore_guard (hg : G.length ≤ k) (hv : BoundUpdates G k)
    (hi : ¬BothSigns G i) (hw : Walk G x.pc w y.pc)
    (he : (y.stock i : ℤ) = x.stock i + effect w i)
    (hs : reserve k F ≤ min (x.stock i) (y.stock i)) (hc : w = u ++ v) :
    0 ≤ (x.stock i : ℤ) + effect u i := by
  have := one_sign hg hv hi hw _ _ hc
  rw [reserve,mul_assoc] at hs
  rw [hc,effect_append] at he
  omega

end VASS.Ordinary.Raw.Dyadic
