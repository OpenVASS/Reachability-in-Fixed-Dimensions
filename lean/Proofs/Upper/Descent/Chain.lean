import Statements.Descent
import Proofs.Upper.Descent.Decrease
import Proofs.Upper.RankStep.Theorem

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}

open Budget

noncomputable def counts (s : Chain d) (i : ℕ) := above i s

def Capped (s : Chain d) (r : ℕ) := ∀ i, r < i → above i s = 0

theorem Change.cap (h : Change r s) (hs : s.Capped k) : r.Capped k := by
  obtain ⟨i,_,hi,he⟩ := h.smaller
  intro j hj
  have hle : i ≤ k := by
    by_contra! h
    rw [hs _ h] at hi;omega
  rw [he j (hle.trans_lt hj),hs j hj]

theorem Change.pay {c : ℕ} (h : Change r s) (hs : s.Capped k)
    (hc : Profile.copies c ≤ L) (hr : r.size ≤ elementary c L) :
    Profile.value c r.counts (elementary c L) k < Profile.value c s.counts L k := by
  obtain ⟨i,hi,he,hg⟩ := h.smaller
  have hm : i ≤ k := by
    by_contra! h
    rw [hs _ h] at he;omega
  exact Profile.decrease hc (fun j => (above_le j r).trans hr) hi he hg hm

theorem solve : ∃ c, ∀ {d : ℕ} (s : Chain d) L k,
    s.Problem L → s.Capped k → Profile.copies c ≤ L →
    s.Closed (F (k+2) (Profile.top c L)) := by
  obtain ⟨c,hc⟩ := rank_step
  refine ⟨c,?_⟩
  intro d s L k h hs hl
  suffices he : ∀ N (r : Chain d) M,
      r.Problem M → r.Capped k → Profile.copies c ≤ M →
      Profile.value c r.counts M k ≤ N → r.Closed N from
    he _ s L h hs hl (Profile.upper hl (fun i => (above_le i s).trans h.size) k)
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro r M hr hg hm hn
    rcases hc r M hr with h | ⟨u,hu,hc'⟩
    · exact Exec.weaken h ((Profile.before ..).trans hn)
    · have hd := hc'.pay hg hm hu.size
      have h₁ := (hd.trans_le hn)
      have h₂ := hm.trans ((Nat.le_add_right ..).trans (elementary_ge c M))
      exact Exec.weaken (hc'.closed (ih _ h₁ u _ hu (hc'.cap hg) h₂ le_rfl)) h₁.le

end VASS.Ordinary.Raw.Chain
