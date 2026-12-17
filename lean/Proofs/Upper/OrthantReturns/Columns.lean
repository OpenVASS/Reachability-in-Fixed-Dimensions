import Statements.OrthantReturns
import Proofs.Upper.ConePrices.Natural

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {γ : Row d} {N U : Type} [Fintype N] [Fintype U] {f : N → Stock d}
    {s : N → ℝ} {w₀ : N → List (Arc d)}

private noncomputable def sides (z : Stock d) (r : N → Row d) : Fin d ⊕ Fin d → N → ℤ :=
  Sum.elim (fun i j => if 0 ≤ z i then r j i else 0)
    (fun i j => if z i ≤ 0 then -(r j i) else 0)

private theorem sides_iff (z : Stock d) (r : N → Row d) (s : N → ℝ) :
    (∀ j, 0 ≤ evaluate (sides z r j) s) ↔
      SameSigns z (∑ j, s j • liftRow (r j)) := by
  have ep (i : Fin d) (h : 0 ≤ z i) :
      evaluate (sides z r (.inl i)) s = (∑ j, s j • liftRow (r j)) i := by
    simp [sides,h,evaluate,Finset.sum_apply,liftRow,mul_comm]
  have en (i : Fin d) (h : z i ≤ 0) :
      evaluate (sides z r (.inr i)) s = -(∑ j, s j • liftRow (r j)) i := by
    simp [sides,h,evaluate,Finset.sum_apply,liftRow,mul_comm,Finset.sum_neg_distrib]
  constructor
  · exact fun h i => ⟨fun hi => (ep i hi) ▸ h (.inl i), fun hi =>
      neg_nonneg.mp (by rw [← en i hi]; exact h _)⟩
  intro h
  rintro (i|i)
  · by_cases hi : 0 ≤ z i
    · exact (ep i hi).symm ▸ (h i).1 hi
    simp [sides,hi,evaluate]
  by_cases hi : z i ≤ 0
  · rw [en i hi]
    exact neg_nonneg.mpr ((h i).2 hi)
  simp [sides,hi,evaluate]

/-- Restrict the coefficient cone by the two implications at every
coordinate, then use integral rays. The size of these rays is irrelevant. -/
theorem orthant_columns (r : N → Row d) (hs : 0 ≤ s)
    (hz : ∑ j, s j • liftRow (r j) = z) :
    Conic (fun t => (∃ u : N → ℕ, (fun i => (u i : ℝ)) = t) ∧
      SameSigns z (∑ j, t j • liftRow (r j))) s := by
  let R := sides z r
  let B := Finset.univ.sup fun j => Finset.univ.sup fun i => (R j i).natAbs
  have hf : Fits (B+1) R := by
    intro j i
    exact Nat.le_succ_of_le (le_trans (Finset.le_sup
      (f := fun i => (R j i).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j => Finset.univ.sup fun i => (R j i).natAbs)
        (Finset.mem_univ j)))
  have hr : ∀ j, 0 ≤ evaluate (R j) s := by
    apply (sides_iff z r s).mpr
    rw [hz]
    exact fun _ => ⟨id,id⟩
  obtain ⟨I',fi,t,a,ht,ha,he⟩ := natural_weak (Nat.succ_pos _) hf hs hr
  refine ⟨I',fi,t,a,fun j => ?_,ha,he⟩
  obtain ⟨u,_,hu,eu⟩ := ht j
  refine ⟨⟨u,eu⟩,(sides_iff z r _).mp ?_⟩
  rw [← eu]
  intro i
  simpa [evaluate,Linear.read,R] using
    (show (0 : ℝ) ≤ (Linear.read (R i) u : ℝ) by exact_mod_cast hu i)

end Retain
end VASS.Ordinary.Raw.Terminal
