import Proofs.Upper.Family.Blocks
import Proofs.Upper.Visits.Fits

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

abbrev Bodies (d : ℕ) (s c : I → ℕ) (i : I) := Private d (s i) (c i)

abbrev Base (X : Type) (d : ℕ) (s c : I → ℕ) := Combined X (Bodies d s c)

abbrev Rows (J : Type) (d : ℕ) (s : I → ℕ) (S : Finset I) :=
  J ⊕ (Σ k : ↥S, Equations Empty d (s k.val))

abbrev TestsAt (F : Family I X J T U d s c) (S : Finset I) (i : I) :=
  T ⊕ U i ⊕ (Σ k : ↥S, Outputs (U k.val) (F.part k.val).active (s k.val) (c k.val))

variable [DecidableEq I]

def attach (F : Family I X J T U d s c) (S : Finset I) (i : I) :
    Visits (Base X d s c) (Rows J d s S) (TestsAt F S i) d (s i) (c i) where
  L := Sum.elim (fun j => common _ (F.L j))
    (fun q => localRow (Y := Bodies d s c) q.1.val ((F.part q.1.val).equations q.2))
  O := Sum.elim (fun t => common _ (F.mark t)) (Sum.elim
    (fun t => common _ ((F.part i).O t))
    (fun q => localRow (Y := Bodies d s c) q.1.val ((F.part q.1.val).outputs q.2)))
  left := fun k => common _ ((F.part i).left k)
  right := fun k => common _ ((F.part i).right k)
  level := Sum.elim (F.level i) 0
  space := (F.part i).space
  active := (F.part i).active
  column := (F.part i).column

theorem Valid.attach (hv : F.Valid M) (S : Finset I) (i : I) :
    (F.attach S i).Valid M := by
  refine ⟨hv.positive,?_,?_,fun j => fits_common ((hv.parts i).left j),
    fun j => fits_common ((hv.parts i).right j),?_,(hv.parts i).columns,
    (hv.parts i).support,(hv.parts i).mem,?_⟩
  · rintro (j | ⟨k,j⟩)
    · exact fits_common (hv.equations j)
    · exact fits_local (Y := Bodies d s c) (i := k.val) ((hv.parts k.val).eq_fit j)
  · rintro (t | t | ⟨k,t⟩)
    · exact fits_common (hv.marks t)
    · exact fits_common ((hv.parts i).outputs t)
    · exact fits_local (Y := Bodies d s c) (i := k.val) ((hv.parts k.val).out_fit t)
  · rintro (j | j)
    · exact hv.levels i j
    · exact fun _ => Nat.zero_le _
  · rintro (j | j) v hm
    · exact hv.kills i j v hm
    · exact eval_empty v

end VASS.Linear.Ordered.Family
