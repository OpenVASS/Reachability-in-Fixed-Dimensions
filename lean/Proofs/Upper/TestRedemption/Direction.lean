import Statements.HiddenDirection
import Proofs.Upper.TestRedemption.Account
import Proofs.Upper.SelectionVisits.Project

/-! Rank loss by one gives a normalized line without a sign choice. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}

theorem hidden_direction : HiddenDirection := by
  intro d H R D hr hq
  have h₁ : rankOn (silentSpace H R) D = 1 := by
    have := rankOn_silent H hr
    omega
  have hex : ∃ v ∈ silentSpace H R, ∃ i ∈ D, v i ≠ 0 := by
    by_contra hn
    have he : Determines H R D := by
      rw [determines_iff]
      intro v hv
      refine ⟨hv.1,?_⟩
      intro i hi
      by_contra h
      exact hn ⟨v,hv,i,hi,h⟩
    have := (rank_iff hr).mpr he
    omega
  obtain ⟨v,hv,i,hi,h₀⟩ := hex
  have ho : i ∈ D \ R := Finset.mem_sdiff.mpr ⟨hi,fun he => h₀ (hv.2 i he)⟩
  let w := (v i)⁻¹ • v
  have hw : w ∈ silentSpace H R := (silentSpace H R).smul_mem _ hv
  have hw' : w i = 1 := by simp [w,h₀]
  let e : (silentSpace H R).map (mask D) := ⟨_,w,hw,rfl⟩
  have he : e ≠ 0 := by
    intro hz
    have hm : mask D w = 0 := congrArg Subtype.val hz
    exact one_ne_zero (hw'.symm.trans (mask_zero.mp hm i hi))
  refine ⟨i,ho,w,hw,hw',?_⟩
  intro x hx y hy heq j hj
  have hxy : x-y ∈ silentSpace H R :=
    ⟨H.sub_mem hx hy,fun k hk => sub_eq_zero.mpr (heq k hk)⟩
  let z : (silentSpace H R).map (mask D) := ⟨_,x-y,hxy,rfl⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' e he).mp h₁ z
  have ht : c • mask D w = mask D (x-y) := congrArg Subtype.val hc
  have eq (k : Fin d) (hk : k ∈ D) : c * w k = x k - y k := by
    simpa [mask_apply,hk] using congrFun ht k
  rw [← eq j hj,← eq i hi,hw',mul_one]

end VASS.Ordinary.Raw.Terminal.Redemption
