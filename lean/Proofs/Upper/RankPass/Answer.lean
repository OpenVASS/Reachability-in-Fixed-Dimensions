import Proofs.Upper.RankPass.Change
import Proofs.Upper.MixedPair.Original
import Proofs.Upper.RankSchedule.Offer

/-! Original labels see exactly the parameters returned by the lower
call. Inherited labels need no decision here. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

variable {Q M Y K : ℕ}

theorem lower_input (hp : 0 < L) (hd : d ≤ L) (hf : Bounded L s.first) (hz : Bounded L s.last)
    (hu : Tree.LiftAt Job.visit (Good top r b P e X) r X s u)
    (hs : (u.body Job.visit).size ≤ X) (hl : L ≤ X) (hx : X ≤ M) :
    u.Input Job.visit r M := by
  have h := hl.trans hx
  refine ⟨hp.trans_le h,hd.trans h,hu.valid.mono hx,hs.trans hx,?_,?_⟩
  · rw [hu.first]
    exact hf.mono h
  rw [hu.last]
  exact hz.mono h

theorem attach (hp : 0 < L) (hl : L ≤ X) (he : e.Fits X)
    (hu : Tree.LiftAt Job.visit (Good top r b P e X) r X s u)
    (hx : X ≤ M) (hm : M ≤ Y) (hy : Y ≤ K)
    (hq : X ≤ Q) (hb : elementary b (e.initial+K) ≤ Q)
    (solve : (∀ i ∈ u.items, Provides i.visit M Y K) → (u.body Job.visit).Closed K)
    (new : ∀ i ∈ u.items, i.tier ≠ .original → Provides i.visit M Y K)
    (same : ¬∃ i ∈ u.items, (top = false → i.tier ≠ .original) ∧ Event r b P e X Q i) :
    Answer P s L K := by
  refine ⟨M,Y,hl.trans hx,hm,hy,?_⟩
  intro old
  have h : (u.body Job.visit).Closed K := by
    apply solve
    intro i hi
    by_cases ho : i.tier = .original
    · have hg := hu.good i hi
      by_cases hP : P i.visit
      · exact old _ hP
      have hv := hg.1
      simp only [Valid,ho] at hv
      obtain ⟨hd,hr,original⟩ := hv.resolve_right hP
      have test := he.2.1.trans (he.2.2.2.trans (hx.trans hm))
      rcases original M Y K test hy with drop | offer
      · have htop (g : top = false) : i.tier ≠ .original := (hP ((hg.2 g).1 ho)).elim
        exact (same ⟨i,hi,htop,original_event hd hr (he.mono hq) ho
          (hp.trans_le (hl.trans hq)) (drop.mono hb)⟩).elim
      exact offer
    exact new i hi ho
  have exec := hu.project _ _ _ h
  rw [hu.first,hu.last] at exec
  exact exec

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
