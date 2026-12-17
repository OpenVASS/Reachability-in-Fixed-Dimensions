import Statements.ScanProgress

/-! Counting all high descendants before the first product is taken.
Every interval can withdraw up to two marks per coordinate and then
be replaced once. Its lower children receive fresh marks. -/

namespace VASS.Budget.Pending

variable {d B r : ℕ} {l : List (Pending d)} {p : Pending d}

theorem amount_le (p : Pending d) (B : ℕ) :
    amount B p ≤ reserve d B p.tier + unitCost d := by
  have h (b : Bool) : (p.marks b).card ≤ d := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (p.marks b)
  have h₀ := h false
  have h₁ := h true
  unfold amount unitCost
  omega

theorem total_le (h : ∀ p ∈ l, amount B p ≤ r) : total B l ≤ l.length*r := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*r)]
    exact Nat.add_le_add ha hl

theorem initial_le (B : ℕ) (l : List (Pending d)) :
    total B l ≤ ScanState.opening d B l.length := by
  apply total_le
  intro p _
  apply (amount_le p B).trans
  rw [Nat.succ_mul]
  apply Nat.add_le_add_right
  cases p.tier with
  | original => exact le_rfl
  | framed => exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  | last => exact Nat.zero_le _

theorem children_le (h : children B p.tier l) : total B l ≤ reserve d B p.tier := by
  cases g : p.tier with
  | original =>
    rw [g,children] at h
    have bound : total B l ≤ l.length*((B+1)*unitCost d) := by
      apply total_le
      intro a ha
      have hr := h.2 a ha
      apply (amount_le a B).trans
      rw [Nat.succ_mul]
      apply Nat.add_le_add_right
      cases g' : a.tier with
      | original => exact (hr g').elim
      | framed => exact le_rfl
      | last => exact Nat.zero_le _
    exact bound.trans ((Nat.mul_le_mul_right _ h.1).trans (Nat.one_mul _).le)
  | framed =>
    rw [g,children] at h
    have bound : total B l ≤ l.length*unitCost d := by
      apply total_le
      intro a ha
      simpa only [h.2 a ha,reserve,Nat.zero_add] using amount_le a B
    exact bound.trans (Nat.mul_le_mul_right _ h.1)
  | last =>
    rw [g,children] at h
    simp [total,h,reserve]

theorem replace_lt (h : children B p.tier l) : total B l < amount B p := by
  have he := children_le h
  unfold amount
  omega

theorem revoke_lt (B : ℕ) {b : Bool} {j : Fin d} (hj : j ∈ p.marks b) :
    amount B (p.revoke b j) < amount B p := by
  have h := Finset.card_lt_card (Finset.erase_ssubset hj)
  cases b <;> simp [amount,revoke] <;> omega

theorem Change.lt {u v : List (Pending d)} (h : Change B u v) :
    total B v < total B u := by
  cases h with
  | replace s t a k hc =>
    have hk := replace_lt (p := a) hc
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    omega
  | withdraw s t a b i hi =>
    have hk := revoke_lt (p := a) B hi
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

end VASS.Budget.Pending
