import Proofs.Upper.VisitPlan.Steps
import Proofs.Upper.Box.Weights

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}

theorem abs_cast {a : ℤ} {M : ℕ} (h : a.natAbs ≤ M) : |(a : ℝ)| ≤ (M : ℝ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast h

theorem spent_bound (I : Letter d P) (hz : ∀ i, |z i| ≤ α) (ha : 0 ≤ α) (j : Fee d P) :
    |spent I [z] j| ≤ (d * (rowBound d P : ℝ) + 2) * α := by
  rcases j with a|i|i
  · simp only [spent,Sum.elim_inl,List.sum_singleton,evaluate]
    calc
      _ ≤ ∑ i, (rowBound d P : ℝ) * α :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_cast (row_bounded I a i)) (hz i) (abs_nonneg _) (by positivity))
      _ = (d : ℝ) * (rowBound d P : ℝ) * α := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) ha
  · simp only [spent,Sum.elim_inr,Sum.elim_inl,List.sum_singleton,expense_cons,
      expense_nil,add_zero,Linear.Selection.variation]
    have h := abs_add_le |z i| (z i)
    rw [abs_abs] at h
    rw [add_mul]
    linarith only [h,hz i,show 0 ≤ (d : ℝ)*rowBound d P*α by positivity]
  simp only [spent,Sum.elim_inr,List.sum_singleton,expense_cons,
    expense_nil,add_zero,Linear.Selection.variation]
  have h := abs_sub |z i| (z i)
  rw [abs_abs] at h
  rw [add_mul]
  linarith only [h,hz i,show 0 ≤ (d : ℝ)*rowBound d P*α by positivity]

theorem rateBound_pos (d P L : ℕ) : 1 ≤ rateBound d P L := by
  unfold rateBound
  omega

theorem Positions.bounded (hg : BoundUpdates S.graph L) (ho : (S.job T x y).legal o) :
    o.Bounded (rateBound d P L) := by
  obtain ⟨u,hu,he⟩ := ho
  let M : ℝ := (L:ℝ) * u.length
  have hM : 0 ≤ M := by unfold M; positivity
  have hb (i : Fin d) : |liftRow (effect u) i| ≤ M := by
    have he' := effect_bound hu.1.trace.subset i L (fun a ha => hg a ha i)
    simpa [M,liftRow,mul_comm] using abs_cast he'
  rw [← he]
  refine ⟨Nat.cast_nonneg _,?_⟩
  have hs : (∑ i : T, |liftRow (effect u) i|) ≤ d*M := by
    calc
      _ ≤ ∑ _ : T, M := Finset.sum_le_sum fun i _ => hb i
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show T.card ≤ d by simpa using Finset.card_le_univ T)) hM
  have hp : (∑ j, |spent S.letter [liftRow (effect u)] j|) ≤
      Fintype.card (Fee d P) * ((d * (rowBound d P : ℝ) + 2) * M) := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => spent_bound S.letter hb hM j)
  simp only [Positions.step,rateBound,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  unfold M at hs hp
  linarith only [hs,hp,Nat.cast_nonneg (α := ℝ) u.length]

end Retain
end VASS.Ordinary.Raw.Terminal
