import Proofs.Upper.RankPass.Pass
import Proofs.Upper.MixedDescent.Six

/-! Remove the uniform threshold and the elementary cost of the
initial decomposition. All projection uses the designated ports. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

open Bounds

theorem resize {i c g T : ℕ} (hc : c ≤ g) (ht : t ≤ T)
    (h : s.Closed (cutoff i c (max L t))) : s.Closed (cutoff i g (max L T)) :=
  Chain.Exec.weaken h (F_mono _ ((elementary_mono _ (max_le_max_left _ ht)).trans
    (elementary_index hc _)))

theorem from_chains {R : ∀ d, Instance d → Prop} {f : ℕ → ℕ} (c t : ℕ)
    (h : ∀ d A, R d A → ∃ r, ComponentCap A.graph r ∧
      ∀ {L : ℕ} {s : Chain d}, s.Problem L → s.Capped r →
        s.Closed (cutoff (f d) c (max L t))) :
    WitnessBound R f := by
  obtain ⟨a,ha⟩ := initial_size 0
  have hL : Within (elementaryFamily id) (initialSize 0) :=
    ⟨a,fun n => (show initialSize 0 n ≤ Profile.top 0 (initialSize 0 n) from
      Nat.le_add_left ..).trans (ha n)⟩
  obtain ⟨z,hz⟩ := (hL.add (.const t)).elementary c
  refine ⟨z,?_⟩
  intro d A hr reach
  obtain ⟨r,cap,close⟩ := h d A hr
  obtain ⟨s,hp,hg,hc⟩ := route A cap reach 0
  obtain ⟨w,hw,len⟩ := hg.project _ _ _ (close hp hc)
  rw [hg.first,hg.last] at hw
  have hm : max (initialSize 0 A.size) t ≤ initialSize 0 A.size + t :=
    max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  exact ⟨w,hw,len.trans (F_mono _ ((elementary_mono c hm).trans (hz A.size)))⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
