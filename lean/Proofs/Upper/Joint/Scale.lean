import Proofs.Upper.Joint.Model
import Proofs.Upper.Box.Slacks

namespace VASS.Linear

open Finset

theorem simultaneous_large {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ}
    {B N D T t : ℕ} {x : I → ℕ} (ha : Fits B A) (hx : SmallReadings B A x)
    (hi : Fintype.card I ≤ N) (hd : box (Fintype.card I) (Fintype.card J) B ≤ D)
    (hT : D < T) (ht : 1+D+B*(N*D) ≤ t) :
    ∃ y : I → ℕ, (∀ j, read (A j) y = read (A j) x) ∧ Bounded (t*t) y ∧
      ∀ i, T ≤ x i → t*B ≤ y i := by
  classical
  let S := univ.filter (fun i => T ≤ x i)
  have hs : S.card ≤ N := (card_le_univ _).trans hi
  have he (i) (h : i ∈ S) : ∃ v, Kernel A v ∧ (∀ j ∈ (∅ : Set I), v j = 0) ∧
      0 < v i ∧ Bounded D v := by
    have hm := (mem_filter.mp h).2
    obtain ⟨v,hv,hk,hp,_⟩ := direction_at ha hx (hd.trans_lt (hT.trans_le hm))
    exact ⟨v,hk,fun j h => False.elim h,hp,hv.mono hd⟩
  obtain ⟨v,hv,_,hp,hl⟩ := assemble S he
  obtain ⟨u,hu,hg,_⟩ := small_solution ha hx
  refine ⟨fun i => u i + t*B*v i,fun j => ?_,fun i => ?_,fun i hm => ?_⟩
  · rw [read_add,read_smul,hv j,hg j,mul_zero,add_zero]
  · have h₁ : u i ≤ t*D := (hu i).trans (hd.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have h₂ : v i ≤ N*D := (hl i).trans (Nat.mul_le_mul_right D hs)
    calc
      _ ≤ t*D + t*B*(N*D) := Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
      _ = t*(D+B*(N*D)) := by rw [mul_add,mul_assoc t B]
      _ ≤ t*t := Nat.mul_le_mul_left _ (by omega)
  · exact (Nat.le_mul_of_pos_right _ (hp i (mem_filter.mpr ⟨mem_univ _,hm⟩))).trans
      (Nat.le_add_left ..)

end VASS.Linear
