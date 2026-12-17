import Proofs.Upper.Funding.Rule
import Proofs.Upper.Funding.Least

/-! First remove the cases already realized by the linear-margin
rule or by bounded costs or shallowness. It suffices to run the
single-exception test on a least-cost proper price. -/

namespace VASS.Ordinary.Raw

open Chain Bounds

theorem ordinary_case : OrdinaryCase := by
  intro e
  obtain ⟨a,ha⟩ := log_rule
  obtain ⟨_,b,hb⟩ := interior_rule
  obtain ⟨c,hc⟩ := Price.log_test
  have h := elementary_start (id : ℕ → ℕ)
  have h₀ := (h.add (h.elementary e)).elementary a
  obtain ⟨t,ht⟩ := h₀.pair ((h.add (.const 1)).elementary b)
  obtain ⟨s,hs⟩ := outside_residual t
  obtain ⟨f,hf⟩ := ((h.elementary s).add (h.elementary t)).add
    (((h.add h₀).add h₀).elementary c)
  refine ⟨f,?_⟩
  intro d J L i hL hd hj hk hi
  let B := elementary a (L+elementary e L)
  let D := elementary f L
  have he : elementary s L + elementary t L + elementary c (L+B+B) ≤ D := hf L
  have hd' : elementary b (L+1) ≤ elementary t L := (ht L).2
  rcases hs J L hL hd hj hk with hA|hR
  · exact hA.enlarge (by omega)
  rcases hb J L 1 hL hd hj with hA | hsh | ⟨p,hp,_,hm|hm⟩
  · have h₁ : L+1+b ≤ elementary b (L+1) := elementary_ge ..
    exact (constant_ports hA (by omega)).enlarge (by omega)
  · exact False.elim (hR.2.1 (hsh.mono hd'))
  · exact False.elim ((hR.2.2 p hp).not_ge (hm.trans hd'))
  obtain ⟨r,hr,hr'⟩ := Price.minimum hR.1 J.start J.finish
  have h₁ : r.total J.start J.finish ≤ distance J := by
    rw [one_mul] at hm
    exact (hr' p hp).trans hm
  have hB : 0 < B := hL.trans_le ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
    (elementary_ge a (L+elementary e L))))
  rcases ha J L (elementary e L) i hL hd hj hi with hsh|hg
  · exact False.elim (hR.2.1 (hsh.mono (ht L).1))
  obtain ⟨hl,hv,_,hw,_⟩ := hj
  have haa : r.LargeCase J B B :=
    fun R h₁' h₂' => hg R h₁' (h₂'.trans h₁) (fun u hu => h₂'.trans (hr' u hu))
  exact (hc J r L B B hd hl hv hk hr hw hB haa).enlarge (by omega)

end VASS.Ordinary.Raw
