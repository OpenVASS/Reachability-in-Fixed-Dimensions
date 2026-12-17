import Statements.FiniteDescent
import Proofs.Upper.Accounting.Uniform

/-! An actual successful round is retained throughout. There is no upward
closure requirement on the goal or the set of live states. -/

namespace VASS.Budget

open Function Ordinary

variable {a b m n s t w x y z : ℕ} {goal : ℕ → Prop} {live : ℕ → ℕ → Prop}

theorem descent_rounds {R : Estimate}
    (step : ∀ x w, w ≤ n → live x w → ∃ y, R x y ∧ (goal y ∨ ∃ v < w, live y v))
    (hw : w ≤ n) (hx : live x w) (hm : w ≤ m) :
    ∃ y, Rounds R (m+1) x y ∧ goal y := by
  induction m generalizing x w with
  | zero =>
    obtain ⟨y,hy,hg|⟨v,hv,_⟩⟩ := step x w hw hx
    · exact ⟨y,.step hy .done,hg⟩
    · omega
  | succ m ih =>
    obtain ⟨y,hy,hg|⟨v,hv,he⟩⟩ := step x w hw hx
    · exact ⟨y,.step hy .done,hg⟩
    obtain ⟨z,hz,hg⟩ := ih (hv.le.trans hw) he (by omega)
    exact ⟨z,.step hy hz,hg⟩

theorem entry_batch (h : y ≤ (elementary b)^[m+1] (n+x)) :
    Rounds (fun u v => v ≤ elementary b (n+u)) (m+1) x y := by
  induction m generalizing x with
  | zero => exact .step h .done
  | succ m ih =>
    rw [iterate_succ_apply] at h
    refine .step (y := elementary b (n+x)) le_rfl (ih ?_)
    exact h.trans (iterate_nat_mono (elementary_mono b) _ (Nat.le_add_left ..))

theorem entry_width (a b : ℕ) : ∃ c, ∀ s n, n ≤ elementary a s →
    b+2 ≤ elementary c s ∧ elementary b n + 1 ≤ elementary c s := by
  let p := a+b+2
  refine ⟨(b+2)+p+1,?_⟩
  intro s n hn
  have hb : b ≤ elementary p s := by
    have := elementary_ge p s
    unfold p at *
    omega
  have hx : n ≤ elementary p s := hn.trans (elementary_index (by unfold p; omega) s)
  have hh : elementary b n ≤ (F 2)^[b+2] (elementary p s) :=
    plain_paid le_rfl hb le_rfl hx le_rfl
  have he : elementary b n ≤ elementary ((b+2)+p) s := by
    apply hh.trans
    unfold elementary
    rw [iterate_add_apply (F 2) (b+2) p]
    exact iterate_nat_mono (F_mono 2) (b+2) (iterate_nat_mono (F_mono 2) p (by omega))
  constructor
  · exact le_trans (by omega : b+2 ≤ s+((b+2)+p+1)) (elementary_ge _ _)
  · exact (Nat.succ_le_succ he).trans (pad_inc 3 _ _)

end VASS.Budget
