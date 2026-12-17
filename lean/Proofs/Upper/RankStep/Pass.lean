import Proofs.Upper.RankStep.Change
import Proofs.Upper.VisitRule.Theorem

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}

def Pass (L B T : ℕ) (s : Chain d) :=
  let N := (T+1)*B
  Admits B T s ∨ ∃ r, Change r s ∧ Ready (L+N) r ∧ r.size ≤ s.size+2*N

theorem combine (h : Ready L (s.join r)) (u : Pass L B T s)
    (v : Pass L B T r) : Pass L B T (s.join r) := by
  obtain ⟨he,hs,hr⟩ := h
  let N := (T+1)*B
  have hl := Nat.le_add_right L N
  rcases u with hu | ⟨a,ha,hg,hm⟩
  · rcases v with hv | ⟨a,ha,hg,hm⟩
    · exact .inl ⟨he,hu,hv⟩
    · refine .inr ⟨_,ha.right s,⟨he.trans ha.first.symm,hs.mono hl,hg⟩,?_⟩
      rw [size,size];omega
  · refine .inr ⟨_,ha.left r,⟨ha.last.trans he,hg,hr.mono hl⟩,?_⟩
    rw [size,size];omega

theorem whole_pass : ∃ a, ∀ {d : ℕ} (s : Chain d) (L T : ℕ),
    d ≤ L → Ready L s → Pass L (elementary a L) T s := by
  obtain ⟨a,ha⟩ := visit_rule
  refine ⟨a,?_⟩
  intro d s L T hd h
  induction s with
  | bridge x y =>
    have hb := (Nat.le_add_right L a).trans (elementary_ge a L)
    exact .inl (fun i => (h i).trans hb)
  | visit J =>
    obtain ⟨hl,hv,hs,hw,hg⟩ := h
    rcases ha J L T hd hl hv hs hw hg with hp | ⟨K,hK⟩
    · exact .inl hp
    · obtain ⟨r,hr,hg,hm⟩ := lower hK (Nat.le_add_right L _) (Nat.le_add_left _ _)
      exact .inr ⟨_,hr,hg,by rw [size,add_comm];exact hm⟩
  | join s r ih jh => exact combine h (ih h.2.1) (jh h.2.2)

end VASS.Ordinary.Raw.Chain
