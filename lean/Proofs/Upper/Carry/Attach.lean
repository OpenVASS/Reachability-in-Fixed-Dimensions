import Proofs.Upper.Carry.Pay

/-! Restrict a successful lower answer to the inherited occurrences.
Only site lists are enlarged. Both scale parameters and the ceiling
are exactly the ones returned by the lower call. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

variable {d L X Y K M s : ℕ} {α : Type} {F : α → Journey d} {t : Tree d α}
  {u : Tree d (Job d)} {Z : Journey d}

theorem Provides.more (h : Provides Z X s K) (hm : X ≤ M) : Provides Z M s K := by
  obtain ⟨sites,hs,hr,hp⟩ := h
  exact ⟨sites,hs.trans hm,fun a ha => (hr a ha).increase hm,hp⟩

namespace Carry

theorem lower_input (ht : t.Input F 6 L)
    (hu : Tree.Lift Job.visit (Good (fun Z => ∃ i ∈ t.items, F i = Z) L X)
      X (t.body F) u) (hs : (u.body Job.visit).size ≤ X)
    (hl : L ≤ X) (hx : X ≤ Y) : u.Input Job.visit 4 Y := by
  have e := hl.trans hx
  refine ⟨ht.pos.trans_le e,ht.dim.trans e,Tree.ready_four.mpr (hu.valid.mono hx),hs.trans hx,?_,?_⟩
  · rw [hu.first]
    exact ht.first.mono e
  rw [hu.last]
  exact ht.last.mono e

theorem attach
    (hu : Tree.Lift Job.visit (Good (fun Z => ∃ i ∈ t.items, F i = Z) L X)
      X (t.body F) u)
    (hl : L ≤ M) (hm : M ≤ s) (hk : s ≤ K)
    (solve : (∀ j ∈ u.items, Provides j.visit M s K) → (u.body Job.visit).Closed K)
    (new : ∀ j ∈ u.items, j.tier ≠ .original → Provides j.visit M s K) :
    t.Answer F L K := by
  refine ⟨M,s,hl,hm,hk,?_⟩
  intro old
  have h : (u.body Job.visit).Closed K := by
    apply solve
    intro j hj
    by_cases ho : j.tier = .original
    · obtain ⟨i,hi,eq⟩ := (hu.good j hj).1 ho
      rw [← eq]
      exact old i hi
    exact new j hj ho
  have run := hu.project _ _ _ h
  rw [hu.first,hu.last] at run
  exact run

end Carry
end VASS.Ordinary.Raw.Terminal.Mixed
