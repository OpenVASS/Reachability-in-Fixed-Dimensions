import Statements.OuterCost
import Proofs.Upper.Axes.Budget

/-! A polynomial in the local bound for fixed dimension,
and a uniform elementary estimate when the dimension varies. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

theorem count_le {d P : ℕ} {C : Finset (Stock d)} {D : ℕ → Finset (Space d)}
    (hc : SpanCatalogue d P C D) (H : Space d) :
    C.card.choose (dimension H - 1) + 4 ≤ branches d P := by
  have hd : dimension H ≤ d := by
    simpa [dimension,Stock] using H.finrank_le
  unfold branches
  rw [pow_mul]
  apply Nat.add_le_add_right
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self ..).trans ((Nat.descFactorial_le_pow ..).trans
    ((Nat.pow_le_pow_left hc.size _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) (by omega))))

theorem count_budget : ∃ c, ∀ d P, branches d P ≤ elementary c (d+P) := by
  let s (p : ℕ × ℕ) := p.1+p.2
  have h := elementary_start s
  have hd : Bounds.Within (elementaryFamily s) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hp : Bounds.Within (elementaryFamily s) Prod.snd := h.lower fun _ => Nat.le_add_left ..
  have b := ((Bounds.Within.const 2).mul (hp.mul hp)).add (.const 1)
  obtain ⟨c,hc⟩ := (b.pow (hd.mul hd)).add (.const 4)
  exact ⟨c,fun d P => hc (d,P)⟩

end VASS.Ordinary.Raw.Terminal.Outer
