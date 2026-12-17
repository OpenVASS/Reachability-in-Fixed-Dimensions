import Proofs.Upper.Base.Model

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


theorem antitone_above (s : Chain d) (he : i ≤ j) : above j s ≤ above i s := by
  induction s with
  | visit =>
    rw [above,above]
    split_ifs <;> omega
  | bridge => exact le_rfl
  | join s r ih jh => exact Nat.add_le_add ih jh

structure Drop (k : ℕ) (r s : Chain d) : Prop extends Change r s where
  higher : ∃ i, k < i ∧ above i r < above i s ∧ ∀ j, i < j → above j r = above j s

theorem Drop.leaf (h : Change r (visit J)) (hk : k < cycleRank J.graph) :
    Drop k r (visit J) := by
  obtain ⟨i,_,he,hg⟩ := h.smaller
  refine ⟨h,i,?_,he,hg⟩
  by_contra! hh
  have h₁ := hh.trans_lt hk
  have h₂ := antitone_above r h₁.le
  rw [hg _ h₁,above,if_pos le_rfl] at h₂
  rw [above,if_pos h₁.le] at he
  omega

theorem Drop.left (h : Drop k r s) (u : Chain d) : Drop k (r.join u) (s.join u) := by
  obtain ⟨i,hi,he,hg⟩ := h.higher
  refine ⟨h.toChange.left u,i,hi,?_,?_⟩
  · rw [above,above];omega
  · intro j hj;rw [above,above,hg _ hj]

theorem Drop.right (h : Drop k r s) (u : Chain d) : Drop k (u.join r) (u.join s) := by
  obtain ⟨i,hi,he,hg⟩ := h.higher
  refine ⟨h.toChange.right u,i,hi,?_,?_⟩
  · rw [above,above];omega
  · intro j hj;rw [above,above,hg _ hj]

def Check (k L B T : ℕ) (s : Chain d) :=
  let N := (T+1)*B
  (∃ A : Model d, A.Valid s B T) ∨ ∃ r, Drop k r s ∧ Ready (L+N) r ∧ r.size ≤ s.size+2*N

theorem Check.combine (h : Ready L (s.join r)) (hb : 0 < B)
    (u : Check k L B T s) (v : Check k L B T r) : Check k L B T (s.join r) := by
  classical
  obtain ⟨he,hs,hr⟩ := h
  let N := (T+1)*B
  have hl := Nat.le_add_right L N
  rcases u with ⟨A,hu⟩ | ⟨a,ha,hg,hm⟩
  · rcases v with ⟨C,hv⟩ | ⟨a,ha,hg,hm⟩
    · exact .inl ⟨_,Model.combine hu hv he hb⟩
    · refine .inr ⟨_,ha.right s,⟨he.trans ha.first.symm,hs.mono hl,hg⟩,?_⟩
      rw [size,size];omega
  · refine .inr ⟨_,ha.left r,⟨ha.last.trans he,hg,hr.mono hl⟩,?_⟩
    rw [size,size];omega

end VASS.Ordinary.Raw.Chain
