import Statements.Blocks
import Proofs.Upper.Linear.Split

namespace VASS.Linear.Tally

variable {α I J : Type} [DecidableEq I] {l : List α} {x y : I → ℕ} {M : ℕ}

def counts (f : α → I) (l : List α) (i : I) := (l.map f).count i

theorem cons (f : α → I) (a : α) (l : List α) (i : I) :
    counts f (a :: l) i = counts f l i + if f a = i then 1 else 0 := by
  simp [counts,List.count_cons]

theorem split (f : α → I) (l : List α) (x : I → ℕ)
    (hx : ∀ i, x i ≤ counts f l i) :
    ∃ u v, l.Perm (u ++ v) ∧ counts f u = x := by
  induction l generalizing x with
  | nil =>
    refine ⟨[],[],.refl _,funext fun i => ?_⟩
    exact le_antisymm (Nat.zero_le _) (hx i)
  | cons a l ih =>
    simp only [cons] at hx
    by_cases h : 0 < x (f a)
    · let z i := x i - if f a = i then 1 else 0
      have hz (i) : z i ≤ counts f l i := by unfold z;exact Nat.sub_le_iff_le_add.mpr (hx _)
      obtain ⟨u,v,he,hu⟩ := ih z hz
      refine ⟨a::u,v,.cons _ he,funext fun i => ?_⟩
      rw [cons,hu]
      exact Nat.sub_add_cancel (by split <;> subst_vars <;> omega)
    · have hz (i) : x i ≤ counts f l i := by
        have hi := hx i
        split at hi <;> subst_vars <;> omega
      obtain ⟨u,v,he,hu⟩ := ih x hz
      exact ⟨u,a::v,List.perm_cons_append_cons _ he,hu⟩

theorem separate (f : α → I) (l : List α)
    (hx : ∀ i, counts f l i = x i + y i) :
    ∃ u v, l.Perm (u ++ v) ∧ counts f u = x ∧ counts f v = y := by
  obtain ⟨u,v,hp,rfl⟩ := split f l x fun i => (Nat.le_add_right _ _).trans (hx _).ge
  refine ⟨u,v,hp,rfl,funext fun i => Nat.add_left_cancel (n := counts f u i) ?_⟩
  have he := (hp.map f).count_eq i
  rw [List.map_append,List.count_append] at he
  exact he.symm.trans (hx i)

variable [Fintype I]

theorem total (f : α → I) (l : List α) : (∑ i, counts f l i) = l.length := by
  induction l with
  | nil => simp [counts]
  | cons a l ih => simp [cons,Finset.sum_add_distrib,ih]

theorem weighted (f : α → I) (l : List α) (A : I → ℤ) :
    read A (counts f l) = (l.map fun a => A (f a)).sum := by
  induction l with
  | nil => simp [read,counts]
  | cons a l ih =>
    unfold read at *
    simp [cons,mul_add,Finset.sum_add_distrib,ih,add_comm]

end VASS.Linear.Tally
