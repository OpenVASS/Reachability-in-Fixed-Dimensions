import Proofs.Upper.Gains.Orientation

/-! A blocking price only needs a bound on the selected coordinates
at its own exterior port. Neither the opposite port nor the other
exterior coordinates need be bounded. -/

namespace VASS.Ordinary

variable {d M W : ℕ} {G : List (Arc d)} {S : Finset (Fin d)}
    {f : Fin d → ℕ} {rev : Bool} {x y z : Config d} {u v : List (Arc d)}

theorem read_nonneg (f x : Fin d → ℕ) : 0 ≤ Linear.read (signed false f) x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem read_nonpos (f x : Fin d → ℕ) : Linear.read (signed true f) x ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Int.natCast_nonneg _)) (Int.natCast_nonneg _)

theorem Blocks.endpoint (h : Blocks G rev S f) (hb : Linear.Bounded W f)
    (he : ∀ i ∈ S, x.stock i ≤ M) :
    (Linear.read (signed (!rev) f) x.stock).natAbs ≤ d*(W*M) := by
  rw [signed_read]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => W*M)
    (fun i _ => show f i*x.stock i ≤ W*M by
      by_cases hi : i ∈ S
      · exact Nat.mul_le_mul (hb i) (he i hi)
      · simp [h.2.1 i hi]))
  simp

theorem Blocks.loss (h : Blocks G rev S f)
    (hm : ∀ a ∈ G, (pairing (signed (!rev) f) a.change).natAbs ≤ W)
    (hu : Run G x u y) (hv : Run G y v z) :
    (Linear.read (signed (!rev) f) y.stock).natAbs ≤
      (Linear.read (signed (!rev) f) (if rev then z else x).stock).natAbs + G.length*W := by
  cases rev
  · have hl := h.2.2.loss hu.walk hm
    have he := hu.cost_eq (signed true f)
    have h₁ := read_nonpos f y.stock
    simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte] at *
    omega
  · have hl := h.2.2.loss hv.walk hm
    have he := hv.cost_eq (signed false f)
    have h₁ := read_nonneg f y.stock
    simp only [Bool.not_true,↓reduceIte] at *
    omega

theorem Blocks.controlled (h : Blocks G rev S f) : ∃ i ∈ S, Controlled G i := by
  obtain ⟨i,hi⟩ := h.1
  exact ⟨i,Classical.byContradiction fun e => hi.ne' (h.2.1 i e),!rev,f,hi,h.2.2⟩

end VASS.Ordinary
