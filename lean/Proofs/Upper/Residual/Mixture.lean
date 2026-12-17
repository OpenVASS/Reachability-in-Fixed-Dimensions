import Proofs.Upper.Residual.Linear
import Proofs.Upper.Residual.Parts

namespace VASS.Ordinary.Travel.Pricing

open Matrix

variable {d L H T M R m n q r k B : ℕ} {I J : Type}
  {Q : Query d J} {A : I → Arc d → ℤ} {p : I → ℝ} {σ b : ℝ}
  {u v w y z t : List (Arc d)} {bs zs : List (List (Arc d))}

theorem mixture_sub (hw : w.Subperm (copies u m)) (hz : z.Subperm w) (k r : ℕ) :
    (mixture w z k r).Subperm (copies u ((k+1+k*r)*m)) := by
  rw [← copies_mul,copies_add]
  exact (sub_copies hw _).join (sub_copies (hz.trans hw) _)

theorem le_testPower (d L H T r n : ℕ) : n ≤ testPower d L H T r n := by
  unfold testPower
  apply Nat.le_mul_of_pos_left
  exact Nat.add_pos_left (Nat.succ_pos _) _

theorem testPower_pos (hn : 1 ≤ n) : 1 ≤ testPower d L H T r n :=
  hn.trans (le_testPower ..)

theorem Grouped.substitute [Fintype J] (h : Grouped Q w L H bs) (hw : Q.substitute m w)
    (hq : 1 ≤ q) (hs : zs ⊆ bs) (hz : zs.flatten.Subperm (copies w q)) (r : ℕ) :
    ∃ y, Q.substitute (testPower d L H (q*w.length) r (q*m)) y ∧
      y.Perm (mixture (copies w q) zs.flatten (buffer d L H (q*w.length) r) r) := by
  have hl := hz.length_le
  rw [copies_length] at hl
  obtain ⟨y,hy,hp⟩ := h.execute q hq zs hs hl r
  exact ⟨y,substitute_iff.mpr ⟨hy,hp.subperm.trans (mixture_sub (hw.repeat q).sub hz _ _)⟩,hp⟩

theorem cancel_buffer {X Y k r : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X)
    (h : 0 ≤ (k+1)*X + k*r*Y) : 0 ≤ r*Y + 2*X := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < k by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr hk) hX]

end VASS.Ordinary.Travel.Pricing
