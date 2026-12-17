import Statements.RankStep
import Proofs.Upper.SplitVisit.Theorem
import Proofs.Upper.Joint.Theorem

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}

theorem above_le (i : ℕ) (s : Chain d) : above i s ≤ s.size := by
  induction s with
  | visit J => rw [above,size];split <;> omega
  | bridge => exact Nat.zero_le _
  | join s r h g => exact Nat.add_le_add h g

theorem Ready.mono (h : Ready L s) (hl : L ≤ M) : Ready M s := by
  induction s with
  | visit J =>
    obtain ⟨hg,hv,he⟩ := h
    exact ⟨hg.trans hl,fun a e i => (hv a e i).trans hl,he⟩
  | bridge => exact fun i => (h i).trans hl
  | join s r ih jh => exact ⟨h.1,ih h.2.1,jh h.2.2⟩

theorem Problem.mono (h : s.Problem L) (hl : L ≤ M) : s.Problem M :=
  ⟨h.positive.trans_le hl,h.dim.trans hl,h.size.trans hl,h.first.mono hl,
    h.last.mono hl,h.ready.mono hl⟩

theorem Change.left (h : Change r s) (u : Chain d) : Change (r.join u) (s.join u) := by
  obtain ⟨i,hi,he,ht⟩ := h.smaller
  refine ⟨h.first,rfl,⟨i,hi,?_,?_⟩,?_⟩
  · rw [above,above];omega
  · intro j hj;rw [above,above,ht _ hj]
  · rintro a b k ⟨z,m,n,hg,hf,hl⟩
    exact ⟨_,_,_,h.project _ _ _ hg,hf,hl⟩

theorem Change.right (h : Change r s) (u : Chain d) : Change (u.join r) (u.join s) := by
  obtain ⟨i,hi,he,ht⟩ := h.smaller
  refine ⟨rfl,h.last,⟨i,hi,?_,?_⟩,?_⟩
  · rw [above,above];omega
  · intro j hj;rw [above,above,ht _ hj]
  · rintro a b k ⟨z,m,n,hg,hf,hl⟩
    exact ⟨_,_,_,hg,h.project _ _ _ hf,hl⟩

theorem Change.closed (h : Change r s) (he : r.Closed k) : s.Closed k := by
  have hp := h.project _ _ _ he
  rwa [h.first,h.last] at hp

theorem lower (h : Reduced J K L N) (hl : L ≤ M) (hn : N ≤ M) :
    ∃ r, Change r (visit J) ∧ Ready M r ∧ r.size ≤ 2*N+1 := by
  obtain ⟨r,hg,hr,hs⟩ := split_visit _ _ _ _ M h.run (h.length.trans hn)
    (fun a ha i => (h.updates a ha i).trans hl)
  refine ⟨r,⟨hr.first.trans h.start,hr.last.trans h.finish,?_,?_⟩,hg,
    hs.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h.length))⟩
  · refine ⟨cycleRank J.graph, Nat.zero_lt_of_lt h.rank,?_,?_⟩
    · rw [hr.rank _ h.rank,above,if_pos le_rfl];omega
    · intro j hj
      rw [hr.rank _ (h.rank.trans hj),above,if_neg (not_le.mpr hj)]
  · exact fun a b k he => h.project a b k (hr.project _ _ _ he)

end VASS.Ordinary.Raw.Chain
