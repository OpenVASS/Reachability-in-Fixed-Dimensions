import Proofs.Upper.GuardCuts.Split
import Proofs.Upper.Served.Theorem

/-! A comparison on simple cycles is sufficient. There is no
need to enumerate facets, or to count them in the degree. -/

namespace VASS.Ordinary.Raw

open Chain Bounds

theorem guard_cuts : GuardCuts := by
  obtain ⟨t,ht⟩ := Cut.middle_exists
  obtain ⟨c,hc⟩ := Cut.less t
  refine ⟨c,?_⟩
  intro d G L D hd hk hs hh J he hj
  have h := Cut.solve (S := Finset.univ) (n := d) hd hk hs ht (hc L) hh (by simp)
  exact h J he ⟨hj,by simp⟩

theorem Incomparable.unrelated {d F L : ℕ} {J : Journey d}
    (h : Incomparable J L) (hj : Served L J) (hf : 0 < F) : Unrelated J F := by
  intro i j hij hi hj' he
  rcases h i j hij hi.1 hj'.1 he with e|e
  · exact e.funded hj hf hi
  · exact e.funded hj hf hj'

theorem cut_implication : CutImplication := by
  obtain ⟨a,ha⟩ := served_cases
  refine ⟨a,?_⟩
  intro e t f
  rw [← (show ServedTest ↔ GapPorts 3 from served_rule)]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨c,hc⟩ := guard_cuts
    obtain ⟨m,hm⟩ := ha e t f
    have h := elementary_start (id : ℕ → ℕ)
    obtain ⟨g,hg⟩ := (((h.elementary b).add (h.elementary m)).add
      (h.elementary c)).mul ((Within.const 3).pow h)
    refine ⟨g,?_⟩
    intro d J L hl hd hj hk hs
    let D := elementary b L + elementary m L
    have H : ∀ K : Journey d, K.graph = J.graph → Served L K → Incomparable K L →
        HasPorts K D := by
      intro K he hh hi
      have hk' : cycleRank K.graph = 3 := by rw [he,hk]
      rcases hm K L hl hd hh hk' with hw|hw
      · exact hw.enlarge (Nat.le_add_left ..)
      have hf := hl.trans_le ((Nat.le_add_right ..).trans (elementary_ge f L))
      exact (hb K L hl hd hh hk' (he.symm ▸ hs) hw (hi.unrelated hh hf) (hi.unrelated hh (by decide))).enlarge
        (Nat.le_add_right ..)
    have H' := hc _ L D hd hk.le hs H J rfl hj
    exact H'.enlarge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) hd)).trans
      (hg L))
  · rintro ⟨b,hb⟩
    exact ⟨b,fun J L hl hd hj hk hs _ _ _ => hb J L hl hd hj hk hs⟩

end VASS.Ordinary.Raw
