import Proofs.Upper.Base.Step

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


open Budget

noncomputable def remaining (s : Chain d) (k i : ℕ) := above (i+k) s

theorem Drop.pay {c R : ℕ} (h : Drop k r s) (hs : s.Capped R)
    (hc : Profile.copies c ≤ L) (hr : r.size ≤ elementary c L) :
    Profile.value c (r.remaining k) (elementary c L) (R-k) <
      Profile.value c (s.remaining k) L (R-k) := by
  obtain ⟨i,hi,he,hg⟩ := h.higher
  have hm : i ≤ R := by
    by_contra! h
    rw [hs _ h] at he;omega
  apply Profile.decrease (i := i-k) hc (fun j => (above_le (j+k) r).trans hr)
  · omega
  · unfold remaining
    rwa [Nat.sub_add_cancel hi.le]
  · intro j hj
    exact hg (j+k) (by omega)
  · omega

def Strategy (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (s : Chain d) (L : ℕ), s.Problem L →
    let M := elementary c L
    s.Closed M ∨ ∃ r, r.Problem M ∧ Drop k r s

theorem Strategy.solve (h : Strategy k) : ∃ c, ∀ {d : ℕ} (s : Chain d) L R,
    s.Problem L → s.Capped R → Profile.copies c ≤ L →
    s.Closed (F (baseIndex k R) (Profile.top c L)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro d s L R h hs hl
  suffices he : ∀ N (r : Chain d) M,
      r.Problem M → r.Capped R → Profile.copies c ≤ M →
      Profile.value c (r.remaining k) M (R-k) ≤ N → r.Closed N from
    he _ s L h hs hl (Profile.upper hl (fun i => (above_le (i+k) s).trans h.size) (R-k))
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro r M hr hg hm hn
    rcases hc r M hr with h | ⟨u,hu,hc'⟩
    · exact Exec.weaken h ((Profile.before ..).trans hn)
    · have h₁ := (hc'.pay hg hm hu.size).trans_le hn
      have h₂ := hm.trans ((Nat.le_add_right ..).trans (elementary_ge c M))
      exact Exec.weaken (hc'.closed (ih _ h₁ u _ hu (hc'.cap hg) h₂ le_rfl)) h₁.le

theorem Base.solve (h : Base k) : ∃ c, ∀ {d : ℕ} (s : Chain d) L R,
    s.Problem L → s.Capped R → Profile.copies c ≤ L →
    s.Closed (F (baseIndex k R) (Profile.top c L)) :=
  Strategy.solve h.step

theorem Base.witness (h : Base k) : BaseRankWitness k := by
  obtain ⟨c,hc⟩ := h.solve
  exact project_bound (baseIndex k) c hc

end VASS.Ordinary.Raw.Chain
