import Proofs.Upper.StockShare.Inherit
import Proofs.Upper.StockShare.Zero
import Proofs.Upper.TestRedemption.Theorem

/-! At width eight, a rank-two child that cannot use an empty share must
retain three tests. The omitted direction is then a physical unit vector. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}
variable {I : Type} {A : I → Allowance d →ₗ[ℝ] ℝ}
    {a₀ a₁ a₂ : Allowance d} {σ ξ η ρ γ : ℝ}

theorem gap_drop (hp : 0 < gap H T x) : rankOn H T < T.card := by
  rcases (rank_card H T).eq_or_lt with he|hl
  · exact (hp.ne' (Represents.full he x).zero).elim
  exact hl

theorem missing_unit (hs : Supported D H) (hq : rankOn H D = 3)
    (hr : R ⊂ D) (hk : rankOn H R = 2)
    (hD : D.card ≤ 4) (hne : ¬Represents H R x) :
    D.card = 4 ∧ R.card = 3 ∧
      ∃ i ∈ D, D = insert i R ∧ i ∉ R ∧ (fun j => if j = i then (1:ℝ) else 0) ∈ H := by
  have hl := rank_card H R
  have hc := Finset.card_lt_card hr
  have hr' : R.card ≠ 2 := fun he => hne (Represents.full (hk.trans he.symm) x)
  obtain ⟨i,hi,v,hv,h₀,_⟩ := hidden_direction H R D hr.1 (by omega)
  obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp hi
  have he : insert i R = D := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hi hr.1)
    rw [Finset.card_insert_of_notMem ho]
    omega
  refine ⟨by omega,by omega,i,hi,he.symm,ho,?_⟩
  have hv' : (fun j => if j = i then (1:ℝ) else 0) = v := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (if_pos rfl).trans h₀.symm
    rw [if_neg hj]
    by_cases hm : j ∈ D
    · rw [← he] at hm
      exact (hv.2 j ((Finset.mem_insert.mp hm).resolve_left hj)).symm
    exact (hs _ hv.1 j hm).symm
  rw [hv']
  exact hv.1

theorem late_nonzero {P B r k L s₀ h N : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {C : Chunk d} (h₀ : Outer.Late G H J C P B r k L s₀ h N) (hd : d ≤ r+5)
    (hr : R ⊂ J \ C.waiting)
    (hk : rankOn (silentSpace H C.waiting) R = 2)
    (hne : ¬Share (silentSpace H C.waiting) (J \ C.waiting) R A x a₀ 0 0 1 1) :
    (J \ C.waiting).card = 4 ∧ R.card = 3 ∧
      ∃ i ∈ J \ C.waiting, J \ C.waiting = insert i R ∧ i ∉ R ∧
        (fun j => if j = i then (1:ℝ) else 0) ∈ silentSpace H C.waiting := by
  obtain ⟨hw,_,hj,_⟩ := h₀.coordinates hd
  have hq := (rank_supported h₀.support).trans h₀.silent
  exact missing_unit h₀.support hq hr hk (by omega)
    (x:=x) (fun hx => hne (hx.empty_share hr.1 A a₀))

end VASS.Ordinary.Raw.Terminal.Redemption
