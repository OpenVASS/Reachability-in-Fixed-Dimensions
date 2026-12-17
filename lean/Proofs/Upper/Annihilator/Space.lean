import Statements.Annihilator
import Proofs.Upper.Equations.Selection
import Proofs.Upper.Side.Potential
import Proofs.Upper.Ordered.Rows

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Finset

variable {d l r D L M S p q : ℕ} {G w : List (Arc d)}
  {J : Finset (Fin d)} {A : Spine d l r} {c : ℕ → Row d}
  {x y u v : Stocking d} {s t : List (Stage d)} {F : Fin d → Row d}

namespace Spine

theorem agree (A : Spine d l r) (z : Row d) :
    liftRow z ∈ A.space ↔ InSpace A.matrix z :=
  change_field (fun a i => A.matrix i a) z

theorem Potential.covers (hp : A.Potential G c) : CoversClosed G A.space := by
  intro p w hw
  rw [agree]
  simpa using hp.space hw

theorem Valid.supported (ha : A.Valid G J M) : Supported J A.space := by
  intro z hz i hi
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨k,j⟩,rfl⟩ := hy
    simp [liftRow,matrix,(ha.inactive k i hi).2 j]
  | zero => rfl
  | add a b _ _ ha hb => simp [ha,hb]
  | smul t y _ hy => simp [hy]

theorem member (A : Spine d l r) (k : Fin l) (j : Fin r) :
    liftRow (A.weighted D k j) ∈ A.space := by
  have he : liftRow (A.weighted D k j) = (D : ℝ) • liftRow (fun i => A.matrix i (k,j)) := by
    funext i
    simp [liftRow,weighted]
  rw [he]
  exact A.space.smul_mem _ (Submodule.subset_span ⟨(k,j),rfl⟩)

theorem Valid.weight (ha : A.Valid G J M) (k : Fin l) : Fits (D*M) (A.weighted D k) := by
  intro j i
  rw [weighted,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ha.minors.entry _ _)

theorem Valid.equations (ha : A.Valid G J M) :
    ∃ F : Fin d → Row d, Fits (minorSize d M) F ∧ Defines F A.space := by
  obtain ⟨_,_,_,F,_,_,_,_,_,hf,hd,_⟩ := coordinate_selection
    (fun a i => A.matrix i a) M (fun j i => ha.minors.entry i j)
  exact ⟨F,hf,hd⟩

end Spine
end VASS.Ordinary.Raw.Terminal
