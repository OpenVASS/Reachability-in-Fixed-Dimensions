import Proofs.Upper.Lineup.Design

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Lineup

variable {L : Lineup d h}

open scoped Classical

variable {B : Parts d h} {n : (i : Fin h) → Fin (L.len i) → Fin (L.width i) → ℝ}
  {z : (i : Fin h) → Fin (L.len i+1) → Stock d} {E : Fin h → ℝ}

variable {u m : (L.assemble B).X → ℕ}

def inPort (L : Lineup d h) (B : Parts d h) (T : ℕ) (u m : (L.assemble B).X → ℕ)
    (j : Fin (h+1)) :=
  (B.gap j).input (combine T u m ∘ (L.assemble B).gapVar j)

def outPort (L : Lineup d h) (B : Parts d h) (T : ℕ) (u m : (L.assemble B).X → ℕ)
    (j : Fin (h+1)) :=
  (B.gap j).output (combine T u m ∘ (L.assemble B).gapVar j)

variable (ha : L.Packed B c M R N W S Q T)
  (hs : (L.assemble B).Assignment u m (Panel.room M) R S Q T)

include ha hs

theorem Packed.restore (j : Fin (h+1)) :
    Panel.Allows M (L.input j) (L.gap j).first (L.inPort B T u m j) ∧
    Panel.Allows M (L.output j) (L.gap j).last (L.outPort B T u m j) ∧
    (L.gap j).Exec (L.inPort B T u m j) (L.outPort B T u m j) (N*M) := by
  obtain ⟨hl,hr,he⟩ := (ha.low j).restore _ (hs.old j)
    (fun t => hs.answer.ports ((L.assemble B).gapVar j t))
  exact ⟨hl,hr,he.weaken (Nat.mul_le_mul_left _ (ha.ready.lengths _))⟩

theorem Packed.panel_run (i : Fin h) :
    Connects (L.panel i).old (L.outPort B T u m i.castSucc) (L.inPort B T u m i.succ)
      (T*S^145) := by
  have hx := (ha.restore hs i.castSucc).2.1
  have hy := (ha.restore hs i.succ).1
  rw [ha.ready.left,output,Fin.lastCases_castSucc] at hx
  rw [ha.ready.right,input,Fin.cases_succ] at hy
  obtain ⟨n,z,hz,he⟩ := hs.part i
  refine (ha.high i).use _ _ _ n z _ _ rfl rfl hs.answer.size hz hx hy ?_ ?_ ?_
  · intro j
    have hh := hs.levels i j
    rw [ha.original,ha.original] at hh
    exact hh
  · exact ⟨(L.assemble B).privateVar i false,m ∘ (L.assemble B).port i false,
      Assembly.private_injective ..,hs.base i false,he false⟩
  · exact ⟨(L.assemble B).privateVar i true,m ∘ (L.assemble B).port i true,
      Assembly.private_injective ..,hs.base i true,he true⟩

theorem Packed.closed : L.chain.Closed (lengthBound h M N S T) := by
  have hx := (ha.restore hs 0).1
  have hy := (ha.restore hs (Fin.last h)).2.1
  rw [input,Fin.cases_zero] at hx
  rw [output,Fin.lastCases_last] at hy
  unfold Chain.Closed chain
  rw [first,last,← hx.exact_end,← hy.exact_end]
  exact exec _ _ (fun j => (ha.restore hs j).2.2) (ha.panel_run hs)

end Lineup
end
end VASS.Ordinary.Raw.Terminal
