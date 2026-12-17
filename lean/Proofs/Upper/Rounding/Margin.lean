import Proofs.Upper.Rounding.Tour
import Mathlib.Tactic.Linarith

/-! The straight line stays above the lower of its two ends. Subtract
one copy per constituent for rounding. The remaining stock suffices
for the whole next tour and the final path. -/

namespace VASS.Ordinary.Rounding

theorem interpolate_lower {x a u v p k E B : ℤ}
    (hp : 0 < p) (hk : 0 ≤ k) (hl : k ≤ p)
    (hx : B+E ≤ x) (hy : B+E ≤ x+p*a+v) (he : -(p*E) ≤ p*u-k*v) :
    B ≤ x+k*a+u := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hy hk,he]

variable {d p k V : ℕ} {I : Type} [Fintype I] {G T W : List (Arc d)}
    {C : I → List (Arc d)} {n : I → ℕ} {x y : Config d}

def credit (V p : ℕ) (T W : List (Arc d)) (C : I → List (Arc d)) (n : I → ℕ) :=
  (T.length + total C n / p + single C + W.length) * V

def atCut (x : Config d) (T : List (Arc d)) (C : I → List (Arc d))
    (n : I → ℕ) (p k : ℕ) (j : Fin d) : ℤ :=
  x.stock j + (k : ℤ)*effect T j + volume C (fun i => amount p (n i) k) j

theorem credit_eq :
    reserve V p T W C n = credit V p T W C n + single C * V + W.length * V := by
  unfold reserve credit
  rw [← Nat.add_mul,← Nat.add_mul]
  congr 1
  omega

theorem margin (hp : 0 < p) (hk : k ≤ p) (hw : Walk G x.pc W y.pc)
    (hc : ∀ i, SimpleCycle G (C i))
    (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V) (j : Fin d)
    (he : (y.stock j : ℤ) = x.stock j + (p : ℤ)*effect T j + volume C n j + effect W j)
    (hg : reserve V p T W C n ≤ min (x.stock j) (y.stock j)) :
    (credit V p T W C n : ℤ) ≤ atCut x T C n p k j := by
  have hf (i) : (effect (C i) j).natAbs ≤ (C i).length * V := by
    obtain ⟨⟨_,ht⟩,_⟩ := hc i
    exact effect_bound ht.subset j V (fun a ha => hb a ha j)
  have hi := interpolation p k V C n j hp hf
  have hu := effect_bound hw.subset j V (fun a ha => hb a ha j)
  rw [credit_eq] at hg
  apply interpolate_lower (p := p) (k := k) (v := volume C n j)
    (E := (single C * V : ℕ)) (by omega) (by omega) (by omega)
  · omega
  · omega
  · rw [← Nat.cast_mul]
    omega

theorem tour_credit (hp : 0 < p) {u : List (Arc d)}
    (hl : u.length = T.length + total C (fun i => batch p (n i) k)) :
    u.length * V ≤ credit V p T W C n := by
  unfold credit
  apply Nat.mul_le_mul_right
  have := batch_bound p k C n hp
  omega

end VASS.Ordinary.Rounding
