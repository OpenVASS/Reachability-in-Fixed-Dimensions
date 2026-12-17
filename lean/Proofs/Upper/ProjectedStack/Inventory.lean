import Statements.ProjectedStack
import Proofs.Upper.MiddleList.Theorem
import Proofs.Upper.Return.Access

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

open scoped List

namespace Pops

theorem count (h : Pops G W x M w cs r) : cs.length = w.length := by
  induction h with
  | nil => rfl
  | push _ _ _ _ _ _ ih => simp [ih]

theorem legal (h : Pops G W x M w cs r) : Legal W (marking x) r := by
  cases h with
  | nil => rintro u v he i _;simp [(List.append_eq_nil_iff.mp he.symm).1,marking]
  | push _ _ _ _ hl _ => exact hl

theorem short (h : Pops G W x M w cs r) : r.length ≤ M := by
  cases h with
  | nil => exact Nat.zero_le _
  | push _ _ hl _ _ _ => exact hl

theorem same (h : Pops G W x M w cs r) : ∀ i ∈ W, effect r i = effect w i := by
  induction h with
  | nil => exact fun _ _ => rfl
  | push _ he _ _ _ hc ih =>
    intro i hi
    have hu := congrArg (fun t => effect t i) he
    simp only [effect_append,hc.zero i hi,ih i hi,add_zero] at hu
    rw [effect_append,hu]

theorem inventory (h : Pops G W x M w cs r) : w.Perm (r ++ cs.flatten) := by
  induction h with
  | nil => exact .refl _
  | @push w cs r t c a _ he _ _ _ _ ih =>
    calc
      _ ~ r ++ cs.flatten ++ [a] := ih.append_right _
      _ ~ r ++ [a] ++ cs.flatten := by
        rw [List.append_assoc,List.append_assoc]
        exact List.perm_append_comm.append_left _
      _ ~ t ++ c ++ cs.flatten := by rw [he]
      _ ~ _ := by
        rw [List.flatten_append,List.flatten_singleton,List.append_assoc]
        exact List.perm_append_comm.append_left _

theorem take (h : Pops G W x M w cs r) (n : ℕ) :
    ∃ v, Pops G W x M (w.take n) (cs.take n) v := by
  induction h with
  | nil => exact ⟨_,by simp;exact .nil⟩
  | @push w cs r t c a hw he hl ht hg hc ih =>
    by_cases hn : n ≤ w.length
    · rw [List.take_append_of_le_length hn,List.take_append_of_le_length (hn.trans hw.count.ge)]
      exact ih
    have hu := hw.count
    rw [List.take_of_length_le (by simp;omega : (w++[a]).length ≤ n),
        List.take_of_length_le (by simp;omega : (cs++[c]).length ≤ n)]
    exact ⟨_,.push hw he hl ht hg hc⟩

end Pops
end VASS.Ordinary.Raw.Terminal
