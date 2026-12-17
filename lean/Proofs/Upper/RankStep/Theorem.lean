import Proofs.Upper.RankStep.Pass

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}

open Bounds

theorem next_size (a b : ℕ) :
    ∃ c, ∀ L,
      let B := elementary a L
      let T := elementary b B
      T ≤ elementary c L ∧ L + 2*((T+1)*B) ≤ elementary c L := by
  have hl := elementary_start (id : ℕ → ℕ)
  have hB := hl.elementary a
  have hT := hB.elementary b
  exact hT.pair (hl.add ((Within.const 2).mul ((hT.add (.const 1)).mul hB)))

theorem rank_step : RankStep := by
  obtain ⟨a,ha⟩ := whole_pass
  obtain ⟨b,hb⟩ := joint
  obtain ⟨c,hc⟩ := next_size a b
  refine ⟨c,?_⟩
  intro d s L h M
  let B := elementary a L
  let T := elementary b B
  let N := (T+1)*B
  have h₁ : T ≤ M := (hc L).1
  have h₂ : L+2*N ≤ M := (hc L).2
  have hL : L ≤ M := by omega
  have hB : L ≤ B := (Nat.le_add_right ..).trans (elementary_ge a L)
  rcases ha s L T h.dim h.ready with hg | ⟨r,he,hr,hs⟩
  · left
    exact Exec.weaken (hb B s (h.positive.trans_le hB) (h.dim.trans hB)
      (h.size.trans hB) (h.first.mono hB) (h.last.mono hB) hg) h₁
  · refine .inr ⟨r,⟨h.positive.trans_le hL,h.dim.trans hL,?_,?_,?_,?_⟩,he⟩
    · exact hs.trans ((Nat.add_le_add_right h.size (2*N)).trans h₂)
    · rw [he.first];exact h.first.mono hL
    · rw [he.last];exact h.last.mono hL
    · exact hr.mono (show L+N ≤ M by omega)

end VASS.Ordinary.Raw.Chain
