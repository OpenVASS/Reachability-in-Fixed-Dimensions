import Proofs.Upper.Room.Close

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain

variable {P Q : ℕ → ℕ → ℕ → ℕ → Prop} {a e t : ℕ}

theorem FactorTest.combine (h : FactorTest P a e t) (h' : FactorTest Q a e t) :
    FactorTest (fun r w B R => P r w B R ∨ Q r w B R) a e t := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := h'
  have hl := elementary_start (id : ℕ → ℕ)
  obtain ⟨u,hu⟩ := (hl.elementary b).add (hl.elementary c)
  refine ⟨u,?_⟩
  intro d J L π i j k σ hL hd hj hk hs hr hS hg
  exact (AtFactor.combine (P := P) (Q := Q)
    (hb J L π i j k σ hL hd hj hk hs hr hS hg)
    (hc J L π i j k σ hL hd hj hk hs hr hS hg)).enlarge (hu L)

theorem factors : FactorTest SmallFactor a e t ↔ BranchTest Distant a e t := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨u,hu⟩ := large_factors
    obtain ⟨v,hv⟩ := shallow_cost u
    obtain ⟨m,hm⟩ := Price.literal
    have h := elementary_start (id : ℕ → ℕ)
    have h₀ := (h.elementary a).elementary u
    have h₁ := (Within.const 5).mul ((h₀.add (.const 1)).mul h₀)
    have h₂ := ((((h.add (h.elementary c)).add (h.elementary m)).add h₁).add
      (h₀.add h₀)).add (.const 16)
    obtain ⟨b,hb⟩ := h₂.pair ((h.elementary a).elementary v)
    refine ⟨b,?_⟩
    intro d J L π i j k σ hL hd hj hk hs hr hS hg
    let M := elementary a L
    have hM : L ≤ M := (Nat.le_add_right ..).trans (elementary_ge ..)
    have hj' := hj.mono hM
    rcases hu J π i j k σ M _ (hL.trans_le hM) (hd.trans hM) hj' hS with hsh|hlarge
    · exact (hv J M (hd.trans hM) hj' hk.le hsh).enlarge (hb L).2
    have hA := hc J L π i j k σ hL hd hj hk hs hr hS hg
    have hF := hm _ _ _ _ _ L hd hj.length hj.updates hk.le hS.proper hj.run
    exact (close hd hj.updates hA
      (hL.trans_le ((Nat.le_add_right ..).trans (elementary_ge ..))) hF hlarge).enlarge (hb L).1
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    intro d J L π i j k σ hL hd hj hk hs hr hS hg
    exact AtFactor.of_ports (P := SmallFactor) (r := π.total J.start J.finish)
      (w := room J i j) (hc J L π i j k σ hL hd hj hk hs hr hS hg)

theorem factor_implication : FactorImplication := by
  obtain ⟨a,e₀,ha⟩ := distant_implication
  exact ⟨a,e₀,fun e t he => factors.trans (ha e t he)⟩

end VASS.Ordinary.Raw.Reward
