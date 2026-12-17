import Statements.Served
import Proofs.Upper.Walk

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


variable {n : ℕ} {j : Fin d}

@[simp] theorem boost_same (x : Config d) (i : Fin d) (n : ℕ) :
    (boost x i n).stock i = x.stock i+n := by simp [boost]

theorem boost_other (x : Config d) (n : ℕ) (h : j ≠ i) :
    (boost x i n).stock j = x.stock j := by simp [boost,h]

theorem boost_ge (x : Config d) (i j : Fin d) (n : ℕ) :
    x.stock j ≤ (boost x i n).stock j :=
  Nat.le_add_right ..

theorem boost_effect (x y : Config d) (i j : Fin d) (n : ℕ) :
    ((boost y i n).stock j : ℤ) - (boost x i n).stock j =
      (y.stock j : ℤ) - x.stock j := by
  simp only [boost,Nat.cast_add]
  omega

theorem boost_run (hw : Run G x w y) (i : Fin d) (n : ℕ) :
    Run G (boost x i n) w (boost y i n) := by
  induction hw with
  | nil => exact .nil _
  | @cons x y z a w ha hf _ ih =>
    refine Run.cons (y := boost y i n) ha ⟨hf.1,hf.2.1,fun j => ?_⟩ ih
    have := boost_effect x y i j n
    have := hf.2.2 j
    omega

theorem boost_floor (h : Floor G x j) (i : Fin d) (n : ℕ) :
    Floor G (boost x i n) j := by
  intro p w hw
  have := h _ _ hw
  have := boost_ge x i j n
  omega

theorem Served.inflate (h : Served L J) (i : Fin d) (n : ℕ) :
    Served L (Raw.inflate J i n) := by
  refine ⟨h.length,h.updates,h.strong,boost_run h.run _ _,?_⟩
  intro j hj
  obtain ⟨ha,hb⟩ := h.paid j hj
  exact ⟨boost_floor ha _ _,boost_floor hb _ _⟩

theorem served_boost : ServedBoost := fun _ _ h => h.inflate

end VASS.Ordinary.Raw
