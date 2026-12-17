import Proofs.Upper.FiniteDescent.Count

/-! Compress the batches and the descending states into the three loops
at level three. All numerical parameters are chosen before the live set. -/

namespace VASS.Budget

open Function Ordinary

variable {a b m n s t w x y z : ℕ} {goal : ℕ → Prop} {live : ℕ → ℕ → Prop}

theorem elementary_descent : ElementaryDescent := by
  intro a b
  obtain ⟨c,hc⟩ := entry_width a b
  refine ⟨c+2,?_⟩
  intro s n goal live hn hx step
  obtain ⟨x,hex,w,hw,hs⟩ := hx
  obtain ⟨hb,hm⟩ := hc s n hn
  let N := elementary b n
  let R : Estimate := fun u v => v ≤ elementary b (n+u)
  have hn' : n ≤ N := (Nat.le_add_right n b).trans (elementary_ge b n)
  have progress : ∀ x w, w ≤ n → live x w →
      ∃ y, Rounds R (N+1) x y ∧ (goal y ∨ ∃ v < w, live y v) := by
    intro x w hw h
    obtain ⟨y,hy,he⟩ := step x w hw h
    exact ⟨y,entry_batch hy,he⟩
  obtain ⟨y,hr,hg⟩ := descent_rounds progress hw hs (hw.trans hn')
  have hl : loops R (N+1) x y := .step hr .done
  have hne : n ≤ elementary c s := hn'.trans ((Nat.le_succ _).trans hm)
  have hp : Paid 2 (b+2) (elementary c s) R := elementary_paid le_rfl (by omega) hne
  have he := hp.pack hl hb hm (hex.trans hne) le_rfl
  exact ⟨y,he.trans (F_mono 3 ((F_mono 2 (elementary_step c s)).trans
    (elementary_step (c+1) s))),hg⟩

theorem finite_descent : FixedDescent := by
  intro a b
  obtain ⟨c,hc⟩ := elementary_descent a b
  refine ⟨c,?_⟩
  intro s n goal live hn hx step
  apply hc s n goal live hn hx
  intro x w hw h
  obtain ⟨y,hy,he⟩ := step x w hw h
  have hg : ∀ z, z ≤ elementary b z :=
    fun z => (Nat.le_add_right z b).trans (elementary_ge b z)
  have hz := iterate_nat_le hg (Nat.succ_le_succ (hg n)) x
  exact ⟨y,hy.trans (hz.trans (iterate_nat_mono (elementary_mono b) _ (Nat.le_add_left ..))),he⟩

end VASS.Budget
