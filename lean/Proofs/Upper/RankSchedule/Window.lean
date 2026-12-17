import Statements.ScanProgress
import Proofs.Upper.RankSchedule.Descendants
import Proofs.Upper.Accounting.Scan

/-! The scan invariant and two kinds of withdrawal give concrete
examples of the three changes in a schedule. A hit keeps its actual
markings. It does not need a previously chosen numerical bound on them. -/

namespace VASS.Budget.ScanState

variable {d B n p m : ℕ} {P I : Type} [Fintype P] {u v : ScanState d P I}

theorem Advance.earlier (h : Advance B u v) :
    (v.counter B).Earlier (u.counter B) := by
  cases h with
  | outer h => exact .inl h.lt
  | hit R j z h g =>
    obtain ⟨lo,hi,safe,_⟩ := g
    exact .inr ⟨congrArg (Pending.total B) h,.inl (by simp only [counter]; omega)⟩
  | scale h lo hv hi =>
    exact .inr ⟨congrArg (Pending.total B) h,.inl (by simp only [counter]; omega)⟩
  | inner h w ss =>
    exact .inr ⟨congrArg (Pending.total B) h,.inr
      ⟨by simp only [counter,w],Finset.card_lt_card ss⟩⟩

theorem Advance.total (h : Advance B u v) :
    Pending.total B v.active ≤ Pending.total B u.active := by
  rcases h.earlier with e | ⟨e,_⟩
  · exact e.le
  · exact e.le

theorem initial_bound (W : P → Finset (Fin d)) (hp : Fintype.card P ≤ p) :
    (Scan.initial W).high ≤ Scan.width d (p*d+4) := by
  simp only [Scan.initial,Fintype.card_fin]
  apply Scan.width_mono
  apply Nat.add_le_add_right
  calc
    ∑ q, (W q).card ≤ ∑ _q : P, d := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Fintype.card_fin] using Finset.card_le_univ (W i)
    _ = Fintype.card P * d := by simp
    _ ≤ p*d := Nat.mul_le_mul_right _ hp

theorem fits {R : ℕ → ℕ} {W : P → Finset (Fin d)}
    {valid : P → Scan.Mark (Fin d) → Prop}
    (hu : Pending.total B u.active ≤ opening d B n)
    (hw : Scan.Safe R W valid u.window) (hp : Fintype.card P ≤ p) (hm : u.inner.card ≤ m) :
    (u.counter B).Fits (size d B n p m) := by
  have h := hw.2.1.trans (initial_bound W hp)
  simp only [Counter.Fits,counter,size]
  omega

end VASS.Budget.ScanState
