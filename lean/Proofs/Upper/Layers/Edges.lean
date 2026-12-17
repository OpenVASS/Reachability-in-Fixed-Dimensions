import Statements.Layers
import Proofs.Upper.Actions.Uniform

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}


@[simp] theorem stage_port (k p : ℕ) : stage (port k p) = 2*k :=
  by simp [stage,port,Nat.unpair_pair]

@[simp] theorem stage_middle (k p : ℕ) : stage (middle k p) = 2*k+1 :=
  by simp [stage,middle,Nat.unpair_pair]

@[simp] theorem original_port (k p : ℕ) : original (port k p) = p :=
  by simp [original,port,Nat.unpair_pair]

@[simp] theorem original_middle (k p : ℕ) : original (middle k p) = p :=
  by simp [original,middle,Nat.unpair_pair]

theorem rebuild (h : stage p = 2*k) : port k (original p) = p := by
  rw [port,← h]
  exact Nat.pair_unpair _

@[simp] theorem tag_copy (k : ℕ) (a : Arc d) : tag (copy k a) = false := by
  simp [tag,copy,relabel]

@[simp] theorem tag_debit (k : ℕ) (j : Check d) : tag (debit k j) = true := by
  simp [tag,debit]

@[simp] theorem tag_refund (k : ℕ) (j : Check d) : tag (refund k j) = false := by
  simp [tag,refund]

theorem mem : a ∈ graph G m c ↔
    (∃ k ≤ m, ∃ b ∈ G, copy k b = a) ∨
    (∃ k < m, a = debit k (c k) ∨ a = refund k (c k)) := by
  simp [graph]

theorem flat_length {α β : Type} (s : List α) (f : α → List β) (N : ℕ)
    (h : ∀ a, (f a).length = N) : (s.flatMap f).length = s.length * N := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.flatMap_cons,List.length_append,h,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem length (hl : G.length ≤ L) :
    (graph G m c).length ≤ (m+1)*L + m*2 := by
  rw [graph,List.length_append,flat_length _ (fun k => G.map (copy k)) G.length (by simp),
    flat_length _ (fun k => [debit k (c k),refund k (c k)]) 2 (fun _ => rfl),List.length_range,List.length_range]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _

theorem updates (hv : BoundUpdates G V) (hc : ∀ k < m, ∀ i, (c k).amount i ≤ V) :
    BoundUpdates (graph G m c) V := by
  intro a ha i
  rcases mem.mp ha with ⟨k,_,b,hb,rfl⟩|⟨k,hk,rfl|rfl⟩
  · exact hv b hb i
  · simpa [debit,Check.bill] using hc k hk i
  · simpa [refund,Check.bill] using hc k hk i

end VASS.Ordinary.Travel.Layer
