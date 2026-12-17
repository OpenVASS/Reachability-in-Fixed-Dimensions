import Statements.Tape
import Proofs.Complexity.Bounds

/-! A reader can recover the input without any end-of-tape test.
An arbitrary time bound dominated by one of the chosen bounds suffices. -/

namespace VASS

def readInput : Word → ℕ → Word
  | [], _ => []
  | false::t, n => readInput t (n+1)
  | true::t, n => t.take n

private theorem read_prefix (m n : ℕ) (u : Word) :
    readInput (List.replicate m false ++ true::u) n = u.take (n+m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,readInput,ih,show n+1+m = n+(m+1) by omega]

theorem read_input (w tail : Word) : readInput (inputBits w ++ tail) 0 = w := by
  simp only [inputBits,List.append_assoc,List.cons_append,read_prefix,Nat.zero_add]
  simp

theorem TapeMachine.answers.later {q : ℕ} {M : TapeMachine q} {w : Word} {b : Bool}
    {s t : ℕ} (h : M.answers w s b) (e : s ≤ t) : M.answers w t b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  have hf : M.next (M.next^[s] (M.initial w)) = M.next^[s] (M.initial w) := by
    unfold answers at h
    rw [next]
    rw [h]
  rw [answers,Nat.add_comm,Function.iterate_add_apply,Function.iterate_fixed hf]
  exact h

theorem TapeTime.of_dominated {k c q : ℕ} {L : Word → Prop} (M : TapeMachine q) (p : ℕ → ℕ)
    (hp : ∀ n, p n ≤ pad k c n)
    (h : ∀ w, ∃ t b, t ≤ F k (p w.length) ∧ M.answers w t b ∧ (L w ↔ b = true)) :
    TapeTime k L := by
  refine ⟨q,c,M,fun w => ?_⟩
  obtain ⟨_,b,ht,he,hb⟩ := h w
  exact ⟨b,he.later (ht.trans (F_mono _ (hp _))),hb⟩

end VASS
