import Statements.TerminalUse
import Proofs.Upper.TerminalAnswer.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

variable {I J H X Y : Type} {U : I → Type} {d N P R W S Q T M B A l r : ℕ}
    {s c : I → ℕ} {F : Family I X J H U d s c} {x u h v : X → ℕ}
    [Fintype X]

theorem terminal_use : TerminalUse := by
  intro I J H X U _ d s c F x u h N R S T Q ha
  constructor
  · intro A f Z P B hp hi v
    apply hp.restore v _ (fun i => ha.ports (f i))
    intro i
    obtain ⟨j,hj⟩ := hi.rows i
    have hx : x ∘ f = A.old := funext hi.old
    unfold v
    rw [← hj,ha.exactRows,hj,hx]
  · intro n Y P z B D hd ht f hf
    classical
    apply ht.play D hd (h ∘ f)
    change (∑ i, h (f i)) ≤ S
    rw [← sum_image (f := h) hf.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans ha.size

end VASS.Ordinary.Raw.Terminal
