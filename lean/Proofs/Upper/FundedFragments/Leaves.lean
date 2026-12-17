import Statements.FundedFragments
import Proofs.Upper.FragmentCredit.Theorem

/-! Every leaf uses its nominal scale. Ordinary leaves do not
need any part of the outside deposit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Reservation

theorem Ready.funded (hz : Z.Ready G A V T x a b m L) : Z.Funded T :=
  ⟨hz.grant.subset,hz.funds,hz.grant.fraction.1.le,hz.grant.credit⟩

theorem Funded.part (hz : Z.Funded T) (hα : 0 ≤ α) : (Z.part α).Funded T :=
  ⟨hz.subset,one_offer hz.funds hα,mul_nonneg hα hz.limit,hz.credit⟩

theorem Funded.settles (hz : Z.Funded T) (he : Preserves p q) : Z.Settles V T p q := by
  refine ⟨[],[],[],[],⟨hz.subset,.nil,.nil,by simpa using he⟩,unused_budget hz.funds,by simp,?_⟩
  simpa using mul_nonneg hz.limit hz.credit

end Reservation

namespace Plain

variable {funds : List (Sponsor d P)} {debt : Sponsor d P}

theorem scaled_offers (ho : OfferedList G A a b m) (hσ : 0 ≤ σ) :
    OfferedList G A a b (scaled σ m) := by
  induction ho with
  | nil h => exact .nil h
  | cons ha hb hv _ ih =>
    obtain ⟨z,hz,hv⟩ := hv
    exact .cons ha hb ⟨z,hz,hv.scale hσ⟩ ih

theorem scaled_free (hf : FreeOrder T x p) (hσ : 0 ≤ σ) :
    FreeOrder T (σ • x) (scaled σ p) := by
  intro i hi
  rw [expense_scaled hσ,sum_scaled]
  simp only [Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hf i hi) hσ]

namespace PendingPlan

theorem reserved (hs : Z.Plan G A V T x a b m c j k L h) (funds : List (Sponsor d P))
    (hδ : 0 ≤ δ) : PendingPlan G A Z V T funds δ x a b m c j k L h := by
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨t,ht,hn,he,hp⟩
  exact ⟨_,ht,hn,.ordinary he hp _ hδ⟩

theorem ordinary (hs : Plan G A T x a b m c j k L h) (hz : Z.Funded T)
    (funds : List (Sponsor d P)) (hδ : 0 ≤ δ) :
    PendingPlan G A Z V T funds δ x a b m c j k L h := by
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨t,ht,hn,he,hp⟩
  exact ⟨_,ht,hn,.ordinary (hz.settles he) hp _ hδ⟩

theorem client (hs : (debt.pledge T δ γ ρ).Plan G A V R x a b m c j k L h)
    (hz : Z.Funded T) (hm : debt ∈ funds) (hδ : 0 ≤ δ)
    (hc : ∀ i ∈ T \ R, ρ*γ ≤ δ*debt.cap i) (hf : FreeOrder (T \ R) x m) :
    PendingPlan G A Z V T funds δ x a b m c j k L h := by
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨t,ht,hn,he,hp⟩
  exact ⟨_,ht,hn,.client (hz.settles (.refl _)) hm hδ hc he hp hf⟩

end PendingPlan

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
