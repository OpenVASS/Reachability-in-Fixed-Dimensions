import Statements.VisitBudget
import Proofs.Upper.ConePrices.Theorem
import Proofs.Upper.RetainStock.Account

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {j : Fee d P} {a₀ : PriceCode d P} {s₀ : Row d}

theorem decode_bounded (a : PriceCode d P) (i : Fin d) :
    (decode a i).natAbs ≤ rowBound d P := by
  unfold decode
  have := (a i).isLt
  omega

theorem row_bounded (I : Letter d P) (a : PriceCode d P) (i : Fin d) :
    (row I a i).natAbs ≤ rowBound d P := by
  unfold row
  split
  · exact decode_bounded a i
  simp

theorem row_nonneg (hv : I.admits v) (a : PriceCode d P) : 0 ≤ evaluate (row I a) v := by
  unfold row
  split
  · rename_i h
    apply Conic.induction hv (Q := fun w => 0 ≤ evaluate (decode a) w)
    · simp [evaluate]
    intro u w r hu hw hr
    rw [evaluate_add,evaluate_smul]
    exact add_nonneg (mul_nonneg hr (h _ hu)) hw
  simp [evaluate]

theorem row_of_valid (hs : ∀ i, (s₀ i).natAbs ≤ rowBound d P)
    (he : ∀ v, I.generates v → 0 ≤ evaluate s₀ v) : ∃ a, row I a = s₀ := by
  let a : PriceCode d P := fun i => ⟨(s₀ i + rowBound d P).toNat,by have := hs i; omega⟩
  have e : decode a = s₀ := by
    funext i
    have := hs i
    simp only [decode,a]
    omega
  refine ⟨a,?_⟩
  unfold row
  rw [e,if_pos he]

abbrev generators (I : Letter d P) (a : ↥I) := Letter.row (L := P) a.1

theorem generator_bound (I : Letter d P) : Fits (columnBound d P+1) (generators I) := by
  intro a i
  have := (a.1 i).isLt
  unfold generators Letter.row
  omega

theorem generator_count (I : Letter d P) :
    Fintype.card (↥I) ≤ (2*columnBound d P+1)^d := by
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Finset.card_le_univ I

theorem row_test (hx : ∀ a, 0 ≤ evaluate (row I a) x) : I.admits x := by
  have he := cone_prices _ _ x (Nat.succ_pos _) (generator_bound I)
  refine (fun h => ?_) (he.mpr ?_)
  · obtain ⟨a,ha,rfl⟩ := h
    exact ⟨↥I,inferInstance,fun i => liftRow (generators I i),a,
      fun i => ⟨i.1,i.2,rfl⟩,ha,rfl⟩
  intro s hs
  have hn := generator_count I
  have hb (i) : (s i).natAbs ≤ rowBound d P := by
    apply (hs.1 i).trans
    rw [Fintype.card_fin]
    exact box_mono (Nat.add_le_add_left hn _) hn le_rfl
  have hv : ∀ v, I.generates v → 0 ≤ evaluate s v := by
    rintro _ ⟨a,ha,rfl⟩
    have hh : 0 ≤ (dot s (generators I ⟨a,ha⟩) : ℝ) := by exact_mod_cast hs.2 ⟨a,ha⟩
    simpa [dot,evaluate,generators,liftRow] using hh
  obtain ⟨a,rfl⟩ := row_of_valid hb hv
  exact hx _

end Retain
end VASS.Ordinary.Raw.Terminal
