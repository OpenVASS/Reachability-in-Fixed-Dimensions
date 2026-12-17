import Proofs.Upper.ReturnPrices.Map
import Proofs.Upper.VisitBudget.Theorem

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

def pricedSize (d P L : ℕ) :=
  L + 2*d + (d+Fintype.card (Fee d P)) + d*(rowBound d P*L) + 2*L + 2*rateBound d P L + 1

theorem priced_bound : ∃ b, ∀ d P L, d ≤ L → P ≤ L → pricedSize d P L ≤ elementary b L := by
  let X := {v : ℕ × ℕ × ℕ // v.1 ≤ v.2.2 ∧ v.2.1 ≤ v.2.2}
  let H (v : X) := v.val.2.2
  let D (v : X) := v.val.1
  let U (v : X) := v.val.2.1
  have hh := elementary_start H
  have hd : Bounds.Within (elementaryFamily H) D := hh.lower fun i => i.property.1
  have hp : Bounds.Within (elementaryFamily H) U := hh.lower fun i => i.property.2
  have h := budget_bound hd hp
  have hf : Bounds.Within (elementaryFamily H) (fun i => Fintype.card (Fee (D i) (U i))) :=
    h.lower fun _ => Nat.le_add_right ..
  have hr : Bounds.Within (elementaryFamily H) (fun i => rowBound (D i) (U i)) :=
    h.lower fun _ => Nat.le_add_left ..
  have hb : Bounds.Within (elementaryFamily H) (fun i => rateBound (D i) (U i) (H i)) :=
    (Bounds.Within.const 8).mul ((Bounds.Within.const 1).add
      ((hd.add (hf.mul ((hd.mul hr).add (.const 2)))).mul hh))
  have h₂ := Bounds.Within.const (B := elementaryFamily H) 2
  have hs := ((((((hh.add (h₂.mul hd)).add (hd.add hf)).add
    (hd.mul (hr.mul hh))).add (h₂.mul hh)).add (h₂.mul hb)).add (.const 1))
  obtain ⟨b,hb⟩ := hs
  exact ⟨b,fun d P L hd hp => hb ⟨(d,P,L),hd,hp⟩⟩

theorem feeMap_limited (hg : BoundUpdates G L) (I : Letter d P) (v : Stock d) :
    Pricing.Limited G (feeMap I v) (pricedSize d P L) := by
  rintro (a|i|i) e he
  · have hm : (Linear.Ordered.charge (row I a) e.change).natAbs ≤ d*(rowBound d P*L) := by
      have hu := sum_abs_le (M := rowBound d P*L)
        (fun i => row I a i * e.change i) Finset.univ (fun i => by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (row_bounded I a i) (hg e he i))
      simpa [Linear.Ordered.charge] using hu
    exact hm.trans (by unfold pricedSize;omega)
  all_goals
    have hm : 2*(e.change i).natAbs ≤ pricedSize d P L := by
      have := hg e he i
      unfold pricedSize
      omega
    simp only [feeMap,Sum.elim_inl,Sum.elim_inr]
    split <;> simp [Int.natAbs_mul,hm]

theorem reverseMap_limited (hg : BoundUpdates S.graph L) (ρ : Quote T (Fee d P)) (l : Fin n) :
    Pricing.Limited S.graph (S.reverseMap ρ l) (pricedSize d P L) := by
  rintro (i|j) e he
  · simp only [Positions.reverseMap,Sum.elim_inl]
    split
    · rw [Int.natAbs_neg]
      exact (hg e he i).trans (by unfold pricedSize; omega)
    simp
  exact feeMap_limited hg S.letter (S.old l) j e he

end Retain
end VASS.Ordinary.Raw.Terminal
