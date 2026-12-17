import Proofs.Upper.Room.Sheet

namespace VASS.Ordinary.Raw.Reward

open Space Bounds

def multiplier (L : ℕ) := ((2+L*L)*(1+L*L)+L*L+1)*(L+1)+1

theorem threshold (L T : ℕ) :
    let q := height L T + L*L+1
    q*L < (T+1)*multiplier L ∧ q ≤ (T+1)*multiplier L := by
  dsimp only [multiplier,height,amount]
  constructor <;> ring_nf <;> omega

theorem room_rule : RoomRule := by
  obtain ⟨a,ha⟩ := Raw.budget
  obtain ⟨r,hr⟩ := Raw.allowance a 0
  have h := elementary_start (id : ℕ → ℕ)
  have h' := h.mul h
  have hm : Within (elementaryFamily id) multiplier :=
    ((((((Within.const 2).add h').mul ((Within.const 1).add h')).add h').add
      (.const 1)).mul (h.add (.const 1))).add (.const 1)
  obtain ⟨c,hc⟩ := hm.pair (h.elementary r)
  refine ⟨c,?_⟩
  intro d J π i j k σ L F T hL hd hj hS B hp hw
  let q := height L T + L*L+1
  have hl := Nat.mul_le_mul_left (T+1) (hc L).1
  have hq : q*L < π.total J.start J.finish := (threshold L T).1.trans_le (hl.trans hp)
  have hb : q ≤ room J i j := (threshold L T).2.trans (hl.trans hw)
  have hr' : q ≤ π.total J.start J.finish := (threshold L T).2.trans (hl.trans hp)
  obtain ⟨m,C,W,hC,hm,hU,hW,hW',hs⟩ := hS.supply
  obtain ⟨n,he,hn⟩ := hs q (Nat.succ_pos _) hq
  have hother (l) := large_other (l := l) hS hj.updates hC hn hW hW' he
    (T := T) (by unfold q;omega) hr'
  have ht : T ≤ q := by unfold q height amount;omega
  have done (l : Fin d) := Space.complete (i := l) hj ((hr L).1.trans (hc L).2)
    ((ha d L hd).trans (by unfold scale;omega)) (by unfold scale;omega)
    hC hm hU hW hW' he (fun i => ht.trans (hn i))
  unfold room at hb
  rcases le_max_iff.mp hb with hi | hj'
  · apply done j hS.two.2.2.1.1
    intro l h hl
    by_cases he : l = i
    · subst l;unfold q at hi;omega
    exact hother l h he hl
  · apply done i hS.two.2.1.1
    intro l h hl
    by_cases he : l = j
    · subst l;unfold q at hj';omega
    exact hother l h hl he

end VASS.Ordinary.Raw.Reward
