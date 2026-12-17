import Proofs.Upper.Equations.Projection
import Proofs.Upper.FaceBound.Affine

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

open Equations

theorem change_field {I : Type} (A : I → Price d) (v : Price d) :
    liftRow v ∈ generated A ↔ InSpace (fun j i => A i j) v := by
  obtain ⟨_,⟨_,_,_,hn⟩,hm⟩ := Minor.maximum A (fun _ => True)
  change (fun i => (v i : ℝ)) ∈ spanOver ℝ A ↔ (fun i => (v i : ℚ)) ∈ spanOver ℚ A
  rw [characterize hn hm,characterize hn hm]
  simp only [value_cast,Int.cast_eq_zero]

theorem coordinate_selection : CoordinateSelection := by
  intro I d A M ha
  obtain ⟨h,⟨r,c,_,hn⟩,hm⟩ := Minor.maximum A (fun _ => True)
  have hc := square_cols hn
  refine ⟨h,r,c,rows A r c,by simpa using Fintype.card_le_of_injective c hc,
    square_rows hn,hc,hn,?_,rows_fit ha hn,fun v => characterize hn hm v,?_⟩
  · apply le_antisymm (Equations.span_le (K := ℝ))
    exact fun x hx => solve hn hm x (vanishes hn hm hx)
  · exact change_field A

theorem generated_subtype (S : Set (Price d)) :
    generated (fun i : S => i.val) = Submodule.span ℝ (liftRow '' S) := by
  unfold generated
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨i.val,i.property,rfl⟩
  · rintro ⟨v,hv,rfl⟩;exact ⟨⟨v,hv⟩,rfl⟩

theorem small_equations : SmallEquations := by
  intro d H M hs
  obtain ⟨S,hS,he⟩ := hs
  obtain ⟨_,_,_,A,_,_,_,_,_,ha,hd,_⟩ := coordinate_selection (fun i : S => i.val)
    M (fun i => hS i.val i.property)
  rw [generated_subtype,he] at hd
  exact ⟨A,ha,hd⟩

theorem minor_pos (d M : ℕ) : 1 ≤ minorSize d M :=
  Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem generated_face : GeneratedFace := by
  intro d H f M E B x hs hf hp hx hb
  obtain ⟨A,ha,hd⟩ := small_equations H M hs
  simpa only [Fintype.card_fin] using
    face_estimate A H f _ E B x hd (minor_pos d M) ha hf hp hx hb

end VASS.Linear.Grouping
