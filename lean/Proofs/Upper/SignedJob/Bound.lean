import Statements.SignedJob
import Proofs.Upper.FLOptions.Floor
import Proofs.Upper.FLDual.Original
import Proofs.Upper.VisitPlan.Theorem

/-! Local graphs still yield legal options on the given graph.
A fixed cost coefficient pays for both copies of the observations. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping

variable {d n P D a b L h k B M : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s : ℝ} {i : Fin d} {l : Fin n}
    {K H : Type} [Fintype K] [Fintype H]
    {t : K → Fin n} {w : K → List (Arc d)} {μ ν : K → ℝ}
    {e : K → Timeline.Step n (Fin d) (Charges d P)}
    {f : Fin n → Stock d} {u : List (Arc d)} {Q : Quote (Fin d) (Charges d P)}

theorem accepted (ha : allowed S D l u) : S.accepts l u := by
  obtain ⟨G,hG,_,h⟩ := ha
  exact FL.small_accepts hG h

theorem mask_at (T : Finset (Fin d)) (x : Stock d) (i : Fin d) :
    mask T x i = if i ∈ T then x i else 0 := rfl

theorem coefficient_pos (d P D : ℕ) : 1 ≤ coefficient d P D :=
  (rateBound_pos ..).trans (Nat.le_add_right ..)

theorem masked_bound (hg : BoundUpdates S.graph D) (ho : S.accepts l u) (T : Finset (Fin d)) :
    (∑ i, |mask T (liftRow (effect u)) i|) ≤ (d:ℝ)*(D*u.length:ℝ) := by
  have h (i) : |mask T (liftRow (effect u)) i| ≤ (D:ℝ)*u.length := by
    rw [mask_at]
    split
    · exact FL.movement_bound hg ho _
    rw [abs_zero]
    positivity
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem option_bounded (hg : BoundUpdates S.graph D) (ho : S.accepts l u)
    (O T : Finset (Fin d)) :
    (option S O T l u).Bounded (coefficient d P D) := by
  have h := Positions.bounded (S := S) (T := T) (x := 0) (y := 0) hg
    (o := S.step T l u) ⟨u,ho,rfl⟩
  have h₁ := h.2
  have h₂ := masked_bound hg ho O
  have he : (∑ i, |mask T (liftRow (effect u)) i|) = ∑ i : T, |liftRow (effect u) i| := by
    apply Eq.trans _ (Retain.mass_subtype T (fun i => |liftRow (effect u) i|))
    simp only [mask_at,apply_ite abs,abs_zero]
    rw [← Finset.sum_filter]
    simp [mass]
  refine ⟨Nat.cast_nonneg _,?_⟩
  simp only [option,charges,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,List.sum_singleton,
    Pi.neg_apply,abs_neg,he,coefficient,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  simp only [Positions.step,Fintype.sum_sum_type] at h₁
  linarith only [h₁,h₂]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
