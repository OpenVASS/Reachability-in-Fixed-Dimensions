import Proofs.Upper.Supplied.Least

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain
variable {d L M N B D E F K T : ℕ} {J : Journey d}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {σ : ℤ}

open Interior

theorem supply_rule : SupplyRule := by
  obtain ⟨r,hr⟩ := Reversible.schedule
  have h := elementary_start (id : ℕ → ℕ)
  have hk := h.elementary r
  obtain ⟨a,ha⟩ := hk.price_bound
  obtain ⟨c,hc⟩ := (hk.add hk.fee_bound).add ((hk.mark_factor.add (.const 1)).mul hk)
  refine ⟨a,c,?_⟩
  intro d J L M F hL hd hj hres hM hf
  obtain ⟨π,hp,hs,he,hmin⟩ := least hf
  refine ⟨π,hp,hs,he,?_⟩
  let K := elementary r L
  have h₀ : L ≤ K := (Nat.le_add_right ..).trans (elementary_ge r L)
  have h₁ : K + feeRate K + (markFactor K+1)*K ≤ elementary c L := hc L
  have h₂ : priceBound K ≤ M := le_trans (ha L) hM
  have hx : (markFactor K+1)*K ≤ elementary c L := by omega
  have hy : feeRate K ≤ elementary c L := by omega
  obtain ⟨hl,hv,hsc,hw,hpaid⟩ := hj
  rcases hr J L hd hl hv hsc hw hpaid K le_rfl with hh|⟨s,hz,n,hn⟩
  · exact (hres.2.1 (hh.mono hx)).elim
  have h₃ : K ≤ elementary c L := by omega
  refine ⟨s.count,s.cycles,s.path,s.catalogue,s.number.trans h₃,s.single.trans h₃,
    s.walk,s.path_size.trans h₃,?_⟩
  intro q hq hfee
  rcases alternative s (hd.trans h₀) hn hL hl hv h₀ hw hz hq with
    ⟨u,hu,hu',_⟩|⟨p,hp',hb,ht⟩
  · exact ⟨u,hu,fun t =>
      (Nat.le_mul_of_pos_right q (show 0 < low K by unfold low;omega)).trans (hu' t)⟩
  · exact (hfee.not_ge ((hmin p hp' (hb.mono h₂)).trans (ht.trans
      (Nat.mul_le_mul_left _ hy)))).elim

end VASS.Ordinary.Raw.Reward
