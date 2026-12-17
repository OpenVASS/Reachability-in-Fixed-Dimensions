import Statements.MixedStart
import Proofs.Upper.Axes.Budget

/-! The split at the initial depth test is paid before the first joint call. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d L K a b : ℕ} {W : Journey d} {s : Chain d} {e : Entry}

theorem start_size (a : ℕ) : ∃ c, ∀ L,
    let B := elementary a L
    let U := L + L*Store.width B
    let K := elementary c L
    U ≤ K ∧ B ≤ K ∧ Head.entry L ≤ K ∧ (2*U+1)*L ≤ K := by
  have h := elementary_start (id : ℕ → ℕ)
  have ht := h.elementary a
  have hu := h.add (h.mul (((Within.const 2).mul ht).add (.const 1)))
  have he := (h.add (h.mul h)).add (.const 1)
  have hs := (((Within.const 2).mul hu).add (.const 1)).mul h
  obtain ⟨c,hc⟩ := ((hu.add ht).add he).add hs
  refine ⟨c,?_⟩
  intro L B U K
  have hsum : U + B + Head.entry L + (2*U+1)*L ≤ K := hc L
  omega

end VASS.Ordinary.Raw.Terminal.Mixed
