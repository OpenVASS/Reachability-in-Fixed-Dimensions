import Proofs.Upper.TerminalScale.Uniform
import Proofs.Upper.CommonGap.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel

variable {d h l s k K a b c M N P R W S Q T D E m : ℕ}

theorem terminal_scale : TerminalScale := by
  intro c
  obtain ⟨a,b,hab⟩ := common_gap
  obtain ⟨k,hk⟩ := Resources.uniform a b c
  refine ⟨k,?_⟩
  intro I J _ _ d F Y s hs hd hi hj hf hy
  let W := elementary c (s+s+s)
  obtain ⟨B,R,T,hB,hM,hR,hr,_,sc,hf',hy'⟩ :=
    hab F Y ∅ s W 125 hs hd hi hj (Nat.zero_le _) hf hy
  let M := B^(elementary a s)
  let A : Resources := ⟨M,R,W,unit R W,quota R W,T,elementary a R⟩
  have hmm : 2 ≤ M := le_trans (by omega) hM
  have hsm : s ≤ M := le_trans (by omega) hM
  have hwm : W ≤ M := le_trans (by omega) hM
  have hn : 0 < elementary a R := (hs.trans_le (hsm.trans hR)).trans_le
    ((Nat.le_add_right ..).trans (elementary_ge _ _))
  obtain ⟨u,q,t⟩ := Resources.ranges sc
  let p : Resources.Params a b c := ⟨s,A,hR,rfl,hr,rfl,u,q,t⟩
  refine ⟨A,?_,hf',hy'⟩
  exact Resources.valid A hsm le_rfl (hwm.trans Nat.lt_two_pow_self.le)
    hn (Resources.threshold hmm) sc (hk p)

end VASS.Ordinary.Raw.Terminal
