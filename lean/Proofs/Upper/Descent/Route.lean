import Proofs.Upper.Descent.Chain
import Proofs.Upper.Uniform

namespace VASS.Ordinary

open Budget Bounds Raw.Chain

variable {d r L : ℕ}

def initialSize (c s : ℕ) := Profile.copies c + 2*s+1 + 2^s

theorem initial_size (c : ℕ) : ∃ b, ∀ s, Profile.top c (initialSize c s) ≤ elementary b s := by
  have hs := elementary_start (id : ℕ → ℕ)
  have hi : Within (elementaryFamily id) (initialSize c) :=
    ((((Within.const (Profile.copies c)).add ((Within.const 2).mul hs)).add
      (.const 1)).add ((Within.const 2).pow hs))
  exact ((((hi.elementary c).add ((Within.const (Profile.copies c)).mul hi)).add
    (.const (c+2))).add hi)

theorem route (A : Instance d) (hcap : ComponentCap A.graph r) (h : Reachable A)
    (c : ℕ) : ∃ s : Raw.Chain d, s.Problem (initialSize c A.size) ∧
      s.Represents A.graph A.source A.target ∧ s.Capped r := by
  obtain ⟨w,hw⟩ := h
  let L := initialSize c A.size
  have h₁ : 2*A.size+1 ≤ L := by
    exact ((Nat.add_le_add_right (Nat.le_add_left ..) 1).trans (Nat.le_add_right ..))
  have h₂ : 2^A.size ≤ L := Nat.le_add_left ..
  have h₃ := A.count_le
  have h₄ : A.size ≤ L := by omega
  obtain ⟨s,hr,hg,hm,hk⟩ := split_bounded hw (h₃.trans h₄)
    (fun _ ha i => (A.change_lt ha i).le.trans h₂)
  refine ⟨s,⟨by change 0 < L;omega,A.width_le.trans h₄,hm.trans ?_,?_,?_,hr⟩,hg,
    fun i hi => hk i fun J hs hc => (hcap J.graph J.start J.finish hs hc).trans_lt hi⟩
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₃) 1).trans h₁
  · rw [hg.first];exact fun i => (A.endpoint_lt A.source_le i).le.trans h₂
  · rw [hg.last];exact fun i => (A.endpoint_lt A.target_le i).le.trans h₂

theorem project_bound (f : ℕ → ℕ) (c : ℕ) (hs : ∀ {d : ℕ} (s : Raw.Chain d) L r,
    s.Problem L → s.Capped r → Profile.copies c ≤ L →
    s.Closed (F (f r) (Profile.top c L))) :
    ∃ b, ∀ {d : ℕ} (A : Instance d) (r : ℕ), ComponentCap A.graph r → Reachable A →
      Short A (cutoff (f r) b A.size) := by
  obtain ⟨b,hb⟩ := initial_size c
  refine ⟨b,?_⟩
  intro d A r hcap h
  obtain ⟨s,hp,hg,hc⟩ := route A hcap h c
  have hl : Profile.copies c ≤ initialSize c A.size := by
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have he := hs _ _ _ hp hc hl
  obtain ⟨w,hw,hw'⟩ := hg.project _ _ _ he
  rw [hg.first,hg.last] at hw
  exact ⟨w,hw,hw'.trans (F_mono _ (hb A.size))⟩

end VASS.Ordinary
