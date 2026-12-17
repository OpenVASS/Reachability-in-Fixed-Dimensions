import Proofs.Upper.Multiple.Insert

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}

def repeatList (cs : List (List (Arc d))) (m : ℕ) :=
  (List.replicate m cs).flatten

theorem repeatList.length (cs : List (List (Arc d))) (m : ℕ) :
    (repeatList cs m).length = m * cs.length := by
  simp [repeatList,List.length_flatten,List.sum_replicate]

theorem repeatList.flatten (cs : List (List (Arc d))) (m : ℕ) :
    (repeatList cs m).flatten = copies cs.flatten m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show repeatList cs (m+1) = cs ++ repeatList cs m from rfl,List.flatten_append,
      ih,copies_succ]

theorem repeatList.subset (cs : List (List (Arc d))) (m : ℕ) : repeatList cs m ⊆ cs := by
  intro c h
  obtain ⟨l,hl,hc⟩ := List.mem_flatten.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
  exact hc

def adjust (R : ℕ) (A : ℤ) := ((R+1 : ℕ) - A).toNat

theorem adjust_eq {R : ℕ} {A : ℤ} (h : A.natAbs ≤ R) :
    (adjust R A : ℤ) = (R+1 : ℕ) - A := by unfold adjust;omega

theorem adjust_le {R : ℕ} {A : ℤ} (h : A.natAbs ≤ R) : adjust R A ≤ (R+1)+R :=
  by unfold adjust;omega

def revised (u v : List (Arc d)) (ds : List (List (Arc d))) (R : ℕ) (A C : ℤ) :=
  List.replicate (adjust R A) u ++ List.replicate (adjust R C) v ++ repeatList ds (R+1)

variable {D R₀ : ℕ} {A C : ℤ}

theorem revised.subset (u v : List (Arc d)) (ds : List (List (Arc d))) (R : ℕ) (A C : ℤ) :
    revised u v ds R A C ⊆ u :: v :: ds :=
  List.append_subset.mpr ⟨List.append_subset.mpr
    ⟨List.replicate_subset.mpr (.inr List.mem_cons_self),
      List.replicate_subset.mpr (.inr (List.mem_cons_of_mem _ List.mem_cons_self))⟩,
    fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (repeatList.subset _ _ h))⟩

theorem revised.length (hA : A.natAbs ≤ R₀) (hC : C.natAbs ≤ R₀)
    (h : ds.length ≤ L) :
    (revised u v ds R₀ A C).length ≤ (R₀+1+R₀)+(R₀+1+R₀)+(R₀+1)*L := by
  simp only [revised,List.length_append,List.length_replicate,repeatList.length]
  exact Nat.add_le_add (Nat.add_le_add (adjust_le hA) (adjust_le hC)) (Nat.mul_le_mul_left _ h)

theorem revised.effect_eq (hA : A.natAbs ≤ R₀) (hC : C.natAbs ≤ R₀)
    (hr : ∀ i, (D : ℤ) * effect a i = A * effect u i + C * effect v i) (i : Fin d) :
    effect (copies a D) i + effect (revised u v ds R₀ A C).flatten i =
      ((R₀+1 : ℕ) : ℤ) * effect (u :: v :: ds).flatten i := by
  rw [effect_copies,hr,revised,List.flatten_append,List.flatten_append,repeatList.flatten]
  change _ + effect (copies u (adjust R₀ A) ++ copies v (adjust R₀ C) ++ copies ds.flatten (R₀+1)) i = _
  simp only [List.flatten_cons,effect_append,effect_copies,adjust_eq hA,adjust_eq hC]
  ring

end VASS.Ordinary.Raw.Plane
