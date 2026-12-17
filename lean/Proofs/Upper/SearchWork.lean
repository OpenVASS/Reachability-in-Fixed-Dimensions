import Proofs.Upper.Search
import Proofs.Upper.Measure

/-! At depth at most N every counter is bounded by (N+1) times
the maximum input magnitude. Charge the full branching tree. -/

namespace VASS.Ordinary

def nodeBound (s N : ℕ) := (s+1)*(2^s + 2^s + s*((N+1)*2^s) + 2)^4

def treeBound (s N : ℕ) := (s+1)^N*nodeBound s N

theorem list_budget {α : Type} (f : α → ℕ) (xs : List α) (m : ℕ)
    (h : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ m]
    exact Nat.add_le_add (h _ (by simp)) (ih fun _ hx => h _ (List.mem_cons_of_mem _ hx))

variable {d : ℕ} (A : Instance d)

theorem Instance.local_le {x : Config d} {N : ℕ}
    (hp : x.pc ≤ 2^A.size) (hx : ∀ i, x.stock i ≤ (N+1)*2^A.size) :
    A.localWork x ≤ nodeBound A.size N := by
  have he : (∑ i, x.stock i) ≤ A.size*((N+1)*2^A.size) := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ => (N+1)*2^A.size) (fun i _ => hx i))
    simpa using Nat.mul_le_mul_right ((N+1)*2^A.size) A.width_le
  exact Nat.mul_le_mul (Nat.succ_le_succ A.count_le)
    (Nat.pow_le_pow_left (by omega) _)

theorem Instance.search_le (N n : ℕ) (hn : n ≤ N) (x : Config d)
    (hp : x.pc ≤ 2^A.size) (hx : ∀ i, x.stock i ≤ (N-n+1)*2^A.size) :
    (A.search n x).work ≤ (A.size+1)^n * nodeBound A.size N := by
  induction n generalizing x with
  | zero =>
    rw [search,pow_zero,one_mul]
    exact A.local_le hp hx
  | succ n ih =>
    have h₁ : A.localWork x ≤ nodeBound A.size N :=
      A.local_le hp (fun i => (hx i).trans (Nat.mul_le_mul_right _ (by omega)))
    let m := (A.size+1)^n * nodeBound A.size N
    have h₂ : nodeBound A.size N ≤ m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
    have he : A.localWork x + A.graph.length*m ≤ (A.size+1)^(n+1)*nodeBound A.size N := by
      rw [pow_succ',Nat.mul_assoc,Nat.succ_mul,Nat.add_comm _ ((A.size+1)^n*nodeBound A.size N)]
      exact Nat.add_le_add (h₁.trans h₂) (Nat.mul_le_mul_right _ A.count_le)
    refine le_trans ?_ he
    simp only [search,List.map_map]
    apply Nat.add_le_add_left
    apply list_budget
    intro a ha
    simp only [Function.comp_apply]
    cases hf : a.fire x with
    | none => exact Nat.zero_le _
    | some y =>
      have hy := Arc.fire_iff.mp hf
      apply ih (by omega)
      · rw [hy.2.1]
        exact (A.dst_lt ha).le
      · intro i
        have h₃ := A.change_lt ha i
        have h₄ := hx i
        have h₅ := hy.2.2 i
        rw [show N-n+1 = (N-(n+1)+1)+1 by omega,Nat.succ_mul]
        omega

theorem Instance.search_work (N : ℕ) : (A.search N A.source).work ≤ treeBound A.size N := by
  apply A.search_le _ _ le_rfl _ (A.endpoint_pc A.source_le).le
  intro i
  simpa using (A.endpoint_lt A.source_le i).le

end VASS.Ordinary
