import Statements.FreeTape
import Proofs.Upper.Peeling.Strip

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q k n b t L H M N X Y K : ℕ} {G E w u v c : List (Arc d)}
    {x y z : Config d} {π : Price d} {i j l : Fin d}
    {A B : Tape d} {f g : ℕ → ℕ} {a : Arc d}

def glue {α : Type} (n : ℕ) (u v : ℕ → α) (k : ℕ) := if k < n then u k else v (k-n)

def join (A B : Tape d) : Tape d :=
  ⟨A.length+B.length,glue A.length A.base B.base,glue A.length A.step B.step,
    glue A.length A.sign B.sign,glue A.length A.old B.old⟩

def tail (A : Tape d) (f : ℕ → ℕ) (t : ℕ) := f (A.length+t)

theorem length_join : (join A B).length = A.length+B.length := rfl

@[simp] theorem read_start (A : Tape d) (X : Stocking d) (f : ℕ → ℕ) (i : Fin d) :
    A.read X f 0 i = X i := by simp [read,fixed]

theorem read_step (A : Tape d) (X : Stocking d) (f : ℕ → ℕ) (k : ℕ) (i : Fin d) :
    A.read X f (k+1) i = A.read X f k i + A.base k i + (f k : ℤ)*A.step k i := by
  simp only [read,fixed,sum_range_succ,score_next];omega

theorem read_left (A B : Tape d) (X : Stocking d) (f : ℕ → ℕ)
    (hk : k ≤ A.length) (i : Fin d) :
    (join A B).read X f k i = A.read X f k i := by
  induction k with
  | zero => simp
  | succ k ih => rw [read_step,ih (by omega),read_step];simp [join,glue,show k < A.length from hk]

theorem old_left (A B : Tape d) (X : Stocking d)
    (hk : k ≤ A.length) (i : Fin d) :
    (join A B).read X (join A B).old k i = A.read X A.old k i := by
  rw [read_left _ _ _ _ hk]
  unfold read
  rw [Peel.score_eq (v := A.old) hk (by intro j hj;simp [join,glue,hj])]

theorem read_right (A B : Tape d) (X Y : Stocking d) (f : ℕ → ℕ)
    (hy : ∀ i, (join A B).read X f A.length i = Y i)
    (k : ℕ) (i : Fin d) :
    (join A B).read X f (A.length+k) i = B.read Y (tail A f) k i := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    rw [← add_assoc,read_step,ih,read_step]
    simp [join,glue,tail]

theorem old_right (A B : Tape d) (X Y : Stocking d)
    (hy : ∀ i, A.read X A.old A.length i = Y i) (k : ℕ) (i : Fin d) :
    (join A B).read X (join A B).old (A.length+k) i = B.read Y B.old k i := by
  rw [read_right A B X Y _ (fun j => (old_left _ _ _ le_rfl j).trans (hy j))]
  have h : tail A (join A B).old = B.old := by funext t;simp [tail,join,glue]
  rw [h]

end VASS.Ordinary.Raw.Reward.Layers.Tape
