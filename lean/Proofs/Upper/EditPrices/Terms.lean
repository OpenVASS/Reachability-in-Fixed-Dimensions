import Statements.EditPrices
import Proofs.Upper.PricePlan.Theorem
import Proofs.Upper.EditRequests.Theorem

/-! Every nonzero inventory difference is tested. A zero difference
has zero reserve, including in the case of an idle column. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}

variable {b : A.Removal R}

theorem Lot.Removal.length (b : A.Removal R) :
    b.erased.length ≤ b.copiesUsed * A.query.word.length := by
  have he := b.perm.length_eq
  rw [List.length_append,copies_length] at he
  omega

theorem Lot.Removal.size (b : A.Removal R) (ha : A.Valid h k L M T) :
    b.erased.length ≤ R * M :=
  b.length.trans (Nat.mul_le_mul b.high ha.small.1)

theorem Lot.Removal.subset (b : A.Removal R) (ha : A.Valid h k L M T) :
    b.erased ⊆ A.query.graph := by
  have hu : copies A.query.word b.copiesUsed ⊆ A.query.graph :=
    copies_subset ha.ready.allowed.1.trace.subset _
  exact (List.append_subset.mp (b.perm.subset.trans hu)).2

theorem Lot.Removal.limited (b : A.Removal R) (ha : A.Valid h k L M T) (i : I ⊕ J) :
    (reading (A.map i) b.erased).natAbs ≤ R * M * L :=
  (reading_bound (b.subset ha) ha.limited i).trans (Nat.mul_le_mul_right _ (b.size ha))

variable [Fintype I] [Fintype J]

noncomputable def Lot.term (p : ℕ → I → ℝ) (z : J → ℝ) (A : Lot d I J) :
    Term d (I ⊕ J) Empty :=
  let q := Sum.elim (p A.item.time) z
  ⟨A.query,A.map,q,-(A.query.word.length:ℝ) - q ⬝ᵥ readings A.map A.query.word⟩

theorem Lot.cost (A : Lot d I J) (p : ℕ → I → ℝ) (z : J → ℝ) :
    (A.term p z).gain 1 A.query.word = -(A.query.word.length:ℝ) := by
  simp only [term,Term.gain,value,Nat.cast_one,one_mul]
  ring

theorem Lot.initial (A : Lot d I J) (p : ℕ → I → ℝ) (z : J → ℝ) (r : ℕ) :
    (A.term p z).credit 1 r (copies A.query.word r) = 0 := by
  unfold Term.credit
  conv_lhs => arg 5; rw [← Nat.mul_one r]
  rw [reserve_copies]
  have he : reserve (A.term p z).map (A.term p z).price (A.term p z).offset 1 1
      A.query.word = 0 := by
    rw [reserve,one_mul,show value _ _ _ _ _ = _ from A.cost p z,neg_add_cancel]
  rw [he,mul_zero]

theorem Lot.Resists.erased (he : A.Resists R p z) (b : A.Removal R) :
    (A.term p z).credit 1 0 b.erased ≤ 0 := by
  have h₁ := he b
  simp only [Lot.Removal.move,dotProduct] at h₁
  simp only [term,Term.credit,reserve,value,Nat.cast_zero,zero_mul,add_zero,one_mul,
    dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,readings]
  linarith only [h₁]

theorem Lot.ready (ha : A.Valid h k L M T) (he : A.Resists R p z) :
    (A.term p z).Ready L R 1 := by
  refine ⟨ha.ready,ha.limited,?_⟩
  intro r hr hr' y hy
  change A.query.substitute r y at hy
  obtain ⟨f,hf⟩ := hy.2
  have h₁ := reserve_perm (A.term p z).map (A.term p z).price (A.term p z).offset 1 r hf
  rw [show reserve (A.term p z).map _ _ _ r (copies A.query.word r) = 0
    from A.initial p z r] at h₁
  have h₂ := reserve_append (A.term p z).map (A.term p z).price (A.term p z).offset 1 r 0 y f
  have h₃ : (A.term p z).credit 1 0 f ≤ 0 := by
    by_cases hn : f = []
    · simp [hn,Term.credit,reserve,value]
    exact he.erased ⟨r,y,f,hr,hr',hy.1,hf,hn⟩
  rw [Nat.add_zero,h₁] at h₂
  unfold Term.credit at h₃
  linarith only [h₂,h₃]

end Edits

end VASS.Ordinary.Travel.Pricing
