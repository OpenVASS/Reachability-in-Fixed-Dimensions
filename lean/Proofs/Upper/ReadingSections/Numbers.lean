import Statements.ReadingSections
import Proofs.Upper.ReadingScale.Theorem

/-! The same choice of fraction covers every omitted coordinate and all the later peak requests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem section_numbers {y : Stock d}
    (ht : SectionScale d n K D M B F A α s)
    (hj : j ≤ d) (hx : ∀ i ∈ T \ S, A / D ≤ x i) (hy : ∀ i ∈ T \ S, A / D ≤ y i)
    (hm : ∀ i ∈ T, y i ≤ ((2*M+1:ℕ):ℝ)*A)
    (hp : Future (S \ J) y vs (s (j+1))) :
    SectionTerms T S J x y vs n K B F α (s j) := by
  unfold SectionScale at ht
  constructor
  · intro i hi
    have hc := ht.charge j hj
    rw [totalFee,Nat.cast_add] at hc
    have hl := (mul_le_mul_of_nonneg_left (hm i (Finset.mem_sdiff.mp hi).1) ht.nonneg).trans
      ht.loan
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (totalFee d K n F)) (ht.feasible j)
    rw [totalFee,Nat.cast_add] at hn
    constructor
    · linarith only [hc,hl,hn,hx i hi]
    linarith only [hc,hl,hn,hy i hi]
  intro i hi
  obtain ⟨w,hw,hw'⟩ := hp i hi
  have hh := ht.next j
  rw [peakFactor,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hh
  exact ⟨w,hw,hh.trans (mul_le_mul_of_nonneg_left hw'.le ht.nonneg)⟩

theorem floor_value (z d L : ℕ) (A : ℝ) :
    openingFloor z d L A = A / floorFactor z d L := by
  simp [openingFloor,floorFactor]

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
