import Proofs.Upper.ReturnPrices.Signs

namespace VASS.Ordinary.Raw.Terminal

open Matrix Linear.Timeline Travel.Pricing Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}
variable {H M : ℕ} {base : Fin n → Config d}
variable {Y : ℕ} {b₀ : Arc d} {u₀ w₁ : List (Arc d)}
    {ρ : Quote T (Fee d P)}

noncomputable def feeMap (I : Letter d P) (v : Stock d) : Fee d P → Arc d → ℤ :=
  Sum.elim (fun a e => Linear.Ordered.charge (row I a) e.change)
    (Sum.elim
      (fun i => if 0 ≤ v i then (fun e => 2*e.change i) else (fun _ => 0))
      (fun i => if v i ≤ 0 then (fun e => -2*e.change i) else (fun _ => 0)))

theorem feeMap_eq (I : Letter d P) (hs : SameSigns v (liftRow (effect w₁))) (j : Fee d P) :
    readings (feeMap I v) w₁ j = spent I [liftRow (effect w₁)] j := by
  rcases j with a|i|i
  · simp only [readings,feeMap,Sum.elim_inl,reading_row,spent,List.sum_singleton,evaluate_lift]
  · by_cases hi : 0 ≤ v i
    · have h : 0 ≤ (effect w₁ i : ℝ) := (hs i).1 hi
      simp [readings,feeMap,hi,spent,expense,Linear.Selection.variation,liftRow,abs_of_nonneg h]
      ring
    have h : (effect w₁ i : ℝ) ≤ 0 := (hs i).2 (le_of_not_ge hi)
    simp [readings,feeMap,hi,spent,expense,Linear.Selection.variation,liftRow,abs_of_nonpos h]
  by_cases hi : v i ≤ 0
  · have h : (effect w₁ i : ℝ) ≤ 0 := (hs i).2 hi
    simp [readings,feeMap,hi,spent,expense,Linear.Selection.variation,liftRow,abs_of_nonpos h]
    ring
  have h : 0 ≤ (effect w₁ i : ℝ) := (hs i).1 (le_of_not_ge hi)
  simp [readings,feeMap,hi,spent,expense,Linear.Selection.variation,liftRow,abs_of_nonneg h]

noncomputable def Positions.reverseMap (S : Positions d n P)
    (ρ : Quote T (Fee d P)) (l : Fin n) : ↥T ⊕ Fee d P → Arc d → ℤ :=
  Sum.elim (fun i => if 0 < ρ.rate l i then (fun e => -e.change i) else (fun _ => 0))
    (feeMap S.letter (S.old l))

theorem reverseMap_eq (ρ : Quote T (Fee d P)) (ha : S.accepts l w₁) :
    readings (S.reverseMap ρ l) w₁ = ρ.reverseChange (S.step T l w₁) := by
  funext i
  rcases i with i|j
  · by_cases hi : 0 < ρ.rate l i <;>
      simp [readings,Positions.reverseMap,hi,Quote.reverseChange,Positions.step,liftRow]
  exact feeMap_eq _ ha.2 j

end Retain
end VASS.Ordinary.Raw.Terminal
