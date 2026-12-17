import Statements.RankSchedule

/-! Replacing a lexicographic countdown by the three loops of the
numerical estimate. All three radices refer to the entry size. -/

namespace VASS.Budget

variable {x y z n m a b i j : ℕ} {R : Estimate}

namespace Counter

def code (p : Counter) (n : ℕ) := (p.outer*n + p.band)*n + p.inner

private theorem digit_lt (ha : a < b) (hi : i < n) :
    a*n + i < b*n :=
  calc
    a*n + i < a*n + n := Nat.add_lt_add_left hi _
    _ = (a+1)*n := (Nat.succ_mul a n).symm
    _ ≤ b*n := Nat.mul_le_mul_right _ ha

theorem Fits.bound {p : Counter} (hp : p.Fits n) : p.code n < n*n*n :=
  digit_lt (digit_lt hp.1 hp.2.1) hp.2.2

theorem Earlier.lt {p q : Counter} (h : p.Earlier q) (hp : p.Fits n) :
    p.code n < q.code n := by
  rcases h with h | ⟨ho,h | ⟨hb,h⟩⟩
  · have k : p.outer*n + p.band < q.outer*n + q.band :=
      (digit_lt h hp.2.1).trans_le (Nat.le_add_right ..)
    exact (digit_lt k hp.2.2).trans_le (Nat.le_add_right ..)
  · have k : p.outer*n + p.band < q.outer*n + q.band := by
      rw [ho]
      exact Nat.add_lt_add_left h _
    exact (digit_lt k hp.2.2).trans_le (Nat.le_add_right ..)
  · unfold code
    rw [ho,hb]
    exact Nat.add_lt_add_left h _

end Counter

namespace Rounds

theorem split (h : Rounds R (n+m) x y) :
    ∃ z, Rounds R n x z ∧ Rounds R m z y := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨x,.done,h⟩
  | succ n ih =>
    rw [Nat.succ_add] at h
    cases h with
    | done => exact ⟨_,.done,.done⟩
    | step first rest =>
      obtain ⟨z,a,b⟩ := ih rest
      exact ⟨z,.step first a,b⟩

theorem chunks (h : Rounds R (m*n) x y) : Rounds (Rounds R n) m x y := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_mul] at h
    cases h
    exact .done
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm] at h
    obtain ⟨z,a,b⟩ := h.split
    exact .step a (ih b)

theorem nested (h : Rounds R (n*n*n) x y) : loops R n x y :=
  h.chunks.chunks

end Rounds

end VASS.Budget
