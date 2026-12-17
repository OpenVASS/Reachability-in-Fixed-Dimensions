import Statements.LetterMeet
import Proofs.Upper.ReservedInheritance.Theorem
import Proofs.Upper.ConePrices.Signed
import Proofs.Upper.VisitBudget.Theorem

/-! Integral generators for signed systems of homogeneous
inequalities. Project the nonnegative slack representation back
to the physical space and record its bounded columns as a letter. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {J : Letter d B} {J' : Letter d M} {es : List (Visit d M)}

open Linear.Farkas

theorem column_large (d M : ℕ) : M ≤ columnBound d M := by
  by_cases h : M = 0
  · simp [h]
  apply Nat.le_mul_of_pos_left
  unfold blockSize chunkSize Linear.box
  positivity

theorem linear_letter {ι : Type} [Fintype ι] (U : ι → Row d) (hb : 1 ≤ B)
    (hf : Fits B U) (hm : priceBound d (Fintype.card ι) B ≤ M) :
    ∃ K : Letter d M, ∀ x, K.admits x ↔ ∀ j, 0 ≤ evaluate (U j) x := by
  classical
  let K : Letter d M := Finset.univ.filter fun a =>
    ∀ j, 0 ≤ evaluate (U j) (liftRow (Letter.row (L := M) a))
  refine ⟨K,fun x => ⟨?_,?_⟩⟩
  · intro hx j
    apply hx.induction (Q := fun v => 0 ≤ evaluate (U j) v)
    · simp [evaluate]
    rintro _ w a ⟨u,hu,rfl⟩ hw ha
    rw [evaluate_add,evaluate_smul]
    exact add_nonneg (mul_nonneg ha ((Finset.mem_filter.mp hu).2 j)) hw
  intro hx
  let w : Fin d ⊕ Fin d → ℝ := Sum.elim (fun i => max (x i) 0) (fun i => max (-x i) 0)
  have hp : 0 ≤ w := by
    rintro (i|i) <;> exact le_max_right _ _
  have he : restore w = x := by
    funext i
    simp only [restore,w,Sum.elim_inl,Sum.elim_inr]
    rcases le_total (x i) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];simp
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  let D (j : ι) := both (U j)
  have hfit : Fits B D := by
    rintro j (i|i)
    · exact hf j i
    · simpa [D,both] using hf j i
  have hw := natural_weak hb hfit hp (fun j => by
    rw [show D j = both _ from rfl,restore_eval,he]
    exact hx j)
  rw [←he]
  apply hw.induction (Q := fun y => K.admits (restore y))
  · rw [show restore (0 : Fin d ⊕ Fin d → ℝ) = 0 by ext; simp [restore]]
    exact Conic.zero _
  rintro _ u a ⟨v,hv,hk,rfl⟩ hu ha
  rw [restore_add]
  refine Conic.add (Conic.scale ?_ ha) hu
  rw [Fintype.card_sum,Fintype.card_fin,←two_mul] at hv
  have hv' (i) : (diff v i).natAbs ≤ columnBound d M :=
    (diff_bounded hv i).trans (hm.trans (column_large ..))
  let b := Tally.encode (columnBound d M) (diff v)
  have hE : Letter.row (L := M) b = diff v := funext (fun i => Tally.value_encode (hv' i))
  have hk' (j : ι) : 0 ≤ evaluate (U j) (liftRow (diff v)) := by
    have h := hk j
    rw [show D j = both _ from rfl,read_both] at h
    have h' : 0 ≤ (dot (diff v) (U j) : ℝ) := by exact_mod_cast h
    simpa [dot,evaluate,liftRow,mul_comm] using h'
  refine Conic.single ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · rw [hE];exact hk'
  rw [hE]
  ext i
  simp [liftRow,diff,restore]

end VASS.Ordinary.Raw.Terminal.Redemption
