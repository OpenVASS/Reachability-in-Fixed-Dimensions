import Statements.CommonGap
import Proofs.Upper.Committed.Pool

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {I J : Type} {d n a b c e g k l u X Y H : ℕ} {f : Finset ℕ} {Y₀ : Site d}
    {P R W K S Q T B A D L V U M E t r i j : ℕ}

theorem Site.Ready.subset (h : Y₀.Ready L) : Y₀.guard ⊆ Y₀.test :=
  h.offered.elim (fun a => a.1.subset) And.left

theorem Site.Ready.pool (h : Y₀.Ready L)
    (hx : ∀ i ∈ Y₀.test, Y₀.old i ≤ M ∨ (Travel.cutoff d L L M E : ℤ) ≤ Y₀.old i) :
    let K := multiplier d L L M E
    let U := pieceSize d L L M + returnSize d L L M E
    ∃ n ≤ d, ∃ P : Pool d n, P.Plans Y₀.move ∧
      P.Valid Y₀.graph Y₀.guard Y₀.pc Y₀.old (pieceSize d L L M * L) L K U E ∧
      ∀ z, ∃ b, Block Y₀.graph Y₀.test U b ∧ effect b = P.column z := by
  intro K U
  rcases h.offered with ⟨he,ho⟩|⟨hf,hc⟩
  · obtain ⟨_,n,hn,P,hp,hv⟩ := Pool.pool_rule _ _ _ _ _ _ _ _ _
      h.length h.updates hx ho
    rw [he]
    exact ⟨n,hn,P,hp,hv,hv.block⟩
  exact committed_pool _ _ _ _ _ _ _ _ _ h.updates hf hc

end VASS.Ordinary.Raw.Terminal
