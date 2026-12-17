import Proofs.Upper.Supplied.Choose
import Proofs.Upper.Supplied.Rule

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain
variable {d L M N B D E F K T : ℕ} {J : Journey d}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {σ : ℤ}

theorem branch_implication : BranchImplication := by
  obtain ⟨u,hu⟩ := cut_implication
  obtain ⟨m,r,hr⟩ := supply_rule
  obtain ⟨n,g,hg⟩ := select_axis
  obtain ⟨v,hv⟩ := loop_alternative
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨l,hl⟩ := (h.elementary u).pair (h.elementary m)
  have h₀ := h.elementary l
  obtain ⟨a,ha⟩ := ((h₀.add (h.elementary r)).add (h₀.elementary g)).add (h.elementary v)
  obtain ⟨e₀,he₀⟩ := (h₀.elementary n).pair (h.elementary v)
  refine ⟨a,e₀,?_⟩
  intro e t he
  constructor
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
    obtain ⟨t',ht⟩ := (h.elementary t).pair (h.elementary r)
    obtain ⟨f,hf⟩ := (h.elementary b).pair (h.elementary c)
    apply (hu e t' e).mp
    refine ⟨f,?_⟩
    rintro d J L hL hd hj hk hsep ⟨hres,⟨p,hp,hs,hnear⟩,i,j,hij,hi,hj'⟩ hne h₀'
    obtain ⟨π,hπ,hsmall,hδ,hsu⟩ := hr J L _ _ hL hd hj (hres.mono (ht L).2) (hl L).2
      ⟨p,hp,hs.mono (hl L).1,hnear⟩
    have hx : L ≤ elementary l L := (Nat.le_add_right ..).trans (elementary_ge ..)
    have hF := Budget.elementary_index he L
    have h₁ : elementary n (elementary l L) ≤ elementary e L := (he₀ L).1.trans hF
    have h₂ : 0 < π.total J.start J.finish := lt_of_le_of_lt (Nat.zero_le _) (hres.2.2 π hπ)
    have h₃ := hg J π i _ _ (hd.trans hx) (hj.mono hx) hk.le hπ hsmall h₁ h₂ hδ hi
    have hy : elementary l L + elementary r L + elementary g (elementary l L) +
        elementary v L ≤ elementary a L := ha L
    obtain ⟨k,σ,hS⟩ := sector (K := elementary a L) hj hπ (hsmall.mono (show elementary l L ≤ elementary a L by omega))
      (hsu.mono (by omega)) h₂ hδ (h₃.mono (by omega)) hne h₀' hij hi hj'
    have ht' := hres.mono (ht L).1
    rcases hv J π i k σ _ _ hj.length hj.updates hj.run hπ hS.unit hS.motion
      ((he₀ L).2.trans hF) h₂ hδ (hi.motion hj.run) with ⟨q,w,hw,hw'⟩|hD
    · exact (hb J L π i j k σ hL hd hj hk hsep ht' hS
        ⟨q,w,hw,hw'.trans (by omega)⟩).enlarge (hf L).1
    · exact (hc J L π i j k σ hL hd hj hk hsep ht' hS hD).enlarge (hf L).2
  · exact fun hgap => ⟨general hgap,general hgap⟩

end VASS.Ordinary.Raw.Reward
