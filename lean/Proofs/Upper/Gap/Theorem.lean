import Proofs.Upper.Gap.Prepare
import Proofs.Upper.Gap.Budget
import Proofs.Upper.Base.Theorem

/-! All visits below the cap use one gap. High visits pass an
independent test at a threshold covering every candidate gap.
Failure at a high visit strictly decreases a rank above the cap. -/

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


theorem GapPorts.strategy (h : GapPorts k) : Strategy k := by
  obtain ⟨c,a,ha⟩ := Gap.prepare h
  obtain ⟨b,hb⟩ := Gap.uniform a c
  refine ⟨b,?_⟩
  intro d s L h M
  let D := elementary a L
  let T := Gap.threshold D
  let N := (T+1)*D
  have h₁ : Gap.result c D ≤ M := (hb L).1
  have h₂ : L+2*N ≤ M := (hb L).2
  have hL : L ≤ M := by omega
  have hB : L ≤ D := (Nat.le_add_right ..).trans (elementary_ge a L)
  rcases ha s L T h.positive h.dim h.ready with hA | ⟨r,he,hr,hs⟩
  · exact .inl (Exec.weaken (Gap.Prepared.execute hA (h.positive.trans_le hB)
      (h.dim.trans hB) (h.size.trans hB) (h.first.mono hB) (h.last.mono hB)) h₁)
  · refine .inr ⟨r,⟨h.positive.trans_le hL,h.dim.trans hL,?_,?_,?_,?_⟩,he⟩
    · exact hs.trans ((Nat.add_le_add_right h.size (2*N)).trans h₂)
    · rw [he.first];exact h.first.mono hL
    · rw [he.last];exact h.last.mono hL
    · exact hr.mono (show L+N ≤ M by omega)

theorem GapPorts.witness (h : GapPorts k) : BaseRankWitness k := by
  obtain ⟨c,hc⟩ := h.strategy.solve
  exact project_bound (baseIndex k) c hc

theorem gap_implication : GapImplication := by
  intro k h
  have hw := h.witness
  exact ⟨hw,hw.search,hw.all,hw.search.all⟩

end VASS.Ordinary.Raw.Chain
