import Proofs.Upper.SidePayment.Split

/-! Accumulate separate lists of early and late residuals. In the
first receiving section the selected movements can be pooled with
their own early residuals at no extra visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem Pass.nil (hx : ∀ i ∈ S, 0 ≤ x i) :
    Pass D S x ε ([] : List (Visit d P)) [] [] [] [] := by
  have hp : Ledger.Paid S x [] := by
    intro u hu i hi
    obtain rfl := List.eq_nil_of_prefix_nil hu
    simpa using hx i hi
  exact ⟨rfl,.refl _,.refl _,.nil,.nil,.nil,by simp,hp,hp,by simp,by simp⟩

theorem Split.totals (h : Split I D S x ε p q z w) (i : Fin d) (hi : i ∈ S) :
    (x+p.sum) i ≤ (x+(q.sum+z)) i ∧ (x+p.sum) i ≤ (x+q.sum) i := by
  have ht := congrFun h.old.1 i
  simp only [List.sum_append,List.sum_singleton,Pi.add_apply] at ht
  simp only [Pi.add_apply]
  obtain ⟨hz,hw⟩ := h.signs i hi
  constructor <;> linarith only [ht,hz,hw]

theorem Pass.cons (h : Split C.letter D S x ε C.moves q z w)
    (hc : C.letter.admits q.sum) (hp : Ledger.Paid S x C.moves)
    (ht : Pass D S (x+C.moves.sum) ε cs ds g f t) :
    Pass D S x ε (C::cs) (Retain.replace C q::ds) (z::g) (w::f) ((q.sum+z)::t) := by
  refine ⟨congrArg Nat.succ ht.length,?_,?_,.cons h.first ht.first,.cons h.second ht.second,
    .cons (Conic.add hc h.first) ht.direct,?_,?_,?_,?_,?_⟩
  · change Preserves (C.moves++moves cs) (((q++moves ds)++z::g)++w::f)
    apply (h.old.append ht.old).trans
    constructor
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      ac_rfl
    simp only [expense_append,expense_cons,expense_nil,add_zero]
    exact le_of_eq (by ac_rfl)
  · change Preserves ((q++moves ds)++z::g) ((q.sum+z)::t)
    have he := (Preserves.single (q++[z])).append ht.pool
    rw [List.sum_append,List.sum_singleton] at he
    refine Preserves.trans ?_ he
    constructor
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      ac_rfl
    simp only [expense_append,expense_cons,expense_nil,add_zero]
    exact le_of_eq (by ac_rfl)
  · intro i hi
    obtain ⟨hz,hw⟩ := h.signs i hi
    obtain ⟨hg,hf⟩ := ht.signs i hi
    simp only [expense_cons,List.sum_cons,Pi.add_apply,variation,abs_of_nonpos hz,abs_of_nonpos hw]
    constructor <;> linarith only [hg,hf]
  · exact h.paid.append (ht.paid.mono (fun i hi => (h.totals i hi).2))
  · have hp' : Ledger.Paid S x [q.sum+z] :=
      .single (fun i hi => hp.start hi) (fun i hi => (hp.finish hi).trans (h.totals i hi).1)
    exact hp'.append (ht.paidPool.mono (by
      rw [List.sum_singleton]
      exact fun i hi => (h.totals i hi).1))
  · intro i hi
    have he := ht.early i hi
    simp only [moves_cons,Retain.replace,expense_append,expense_cons,List.sum_append,
      List.sum_cons,Pi.add_apply,variation,List.length_cons,Nat.cast_add,Nat.cast_one] at he ⊢
    linarith only [he,h.early i hi]
  intro i hi
  simp only [expense_cons,List.sum_cons,Pi.add_apply,variation,List.length_cons,
    Nat.cast_add,Nat.cast_one]
  linarith only [ht.late i hi,h.late i hi]

end VASS.Ordinary.Raw.Terminal.Redemption
