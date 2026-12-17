import Proofs.Upper.SelectAxis.Two
import Proofs.Upper.GuardCuts.Theorem
import Proofs.Upper.Accounting.Uniform

/-! Fix the projection and chart bounds before imposing the
relative displacement conditions. The lower cutoff on cost
remains free. -/

namespace VASS.Ordinary.Raw

open Linear.Ordered
variable {d L M N B D E R F T : ℕ} {J : Journey d}
    {G w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Axis d} {C : Chart d} {a b s t : ℤ}

open Bounds Chain

theorem Served.mono (h : Served L J) (hl : L ≤ M) : Served M J :=
  ⟨h.length.trans hl,fun _ e _ => (h.updates _ e _).trans hl,h.strong,h.run,h.paid⟩

theorem LargeAxis.mono (h : LargeAxis J π i F B) (hb : B ≤ D) :
    LargeAxis J π i F D := by
  obtain ⟨A,k,C,hA,hC,he⟩ := h
  exact ⟨A,k,C,hA.mono hb,hC.mono hb,he⟩

theorem along_implication : AlongImplication := by
  obtain ⟨a,ha⟩ := cut_implication
  obtain ⟨m,n,hn⟩ := select_axis
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨e₀,he₀⟩ := (h.elementary a).elementary m
  obtain ⟨c,hc⟩ := (h.elementary a).elementary n
  refine ⟨a,c,e₀,?_⟩
  intro e t he
  constructor
  · rintro ⟨b,hb⟩
    apply (ha e t e).mp
    refine ⟨b,?_⟩
    rintro d J L hl hd hj hg hs ⟨hr,⟨π,hp,hf,hδ⟩,i,j,hij,hi,hj'⟩ hu _
    have h₀ := (Nat.le_add_right L a).trans (elementary_ge a L)
    have h₁ : elementary m (elementary a L) ≤ elementary e L :=
      le_trans (he₀ L) (Budget.elementary_index he L)
    have h₂ : 0 < π.total J.start J.finish := lt_of_le_of_lt (Nat.zero_le _) (hr.2.2 π hp)
    have h₃ := hn J π i _ _ (hd.trans h₀) (hj.mono h₀) hg.le hp hf h₁ h₂ hδ hi
    have h₄ := h₃.mono (show elementary n (elementary a L) ≤ elementary c L from hc L)
    obtain ⟨ht,ho⟩ := two_rule _ _ _ _ _ _ hj.run hp h₄ hu hij hi hj'
    exact hb J L π i j hl hd hj hg hs hr hp hf hδ ht h₄ ho
  · intro hgap
    obtain ⟨b,hb⟩ := hgap.test.general
    refine ⟨b,?_⟩
    intro d J L π i j hl hd hj hg _ _ _ _ F B _ _ _ _
    exact hb J L hl hd hj.length hj.updates hj.run hg.le

end VASS.Ordinary.Raw
