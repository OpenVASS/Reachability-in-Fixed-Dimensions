import Statements.Equations
import Proofs.Upper.Lattice.Space
import Proofs.Upper.Minors.Relation

namespace VASS.Linear.Grouping.Equations
open Minor

variable {I : Type} {d h M : ℕ} {A : I → Price d}
    {r : Fin h → I} {c : Fin h → Fin d}

theorem bound (ha : Fits M A) : MinorBound A (minorSize d M) := by
  have ht := entry_minors (fun j i => A i j) M (fun j i => ha i j)
  rw [Fintype.card_fin] at ht
  intro n s t
  rw [← Matrix.det_transpose]
  exact ht n t s

def rows (A : I → Price d) (r : Fin h → I) (c : Fin h → Fin d)
    (i : Fin d) : Price d :=
  if ∃ k, c k = i then 0 else place (front i c) (cof A r (front i c))

theorem rows_fit (ha : Fits M A) (hn : (square A r c).det ≠ 0) :
    Fits (minorSize d M) (rows A r c) := by
  intro i j
  unfold rows
  split
  · exact Nat.zero_le _
  · rename_i hi
    have hc := front_inj (square_cols hn) (not_exists.mp hi)
    exact place_bound hc (cof_le (bound ha) r _) j

theorem kills (hn : (square A r c).det ≠ 0)
    (hm : ∀ m, Has A (fun _ => True) m → m ≤ h) (i : Fin d) (j : I) :
    ∑ k, A j k * rows A r c i k = 0 := by
  unfold rows
  split
  · simp
  · rename_i hi
    rw [place_dot (front_inj (square_cols hn) (not_exists.mp hi)),expand]
    by_contra he
    exact Nat.not_succ_le_self h (hm _ ⟨_,_,fun _ => trivial,he⟩)

end VASS.Linear.Grouping.Equations
