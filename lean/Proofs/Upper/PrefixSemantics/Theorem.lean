import Proofs.Upper.PrefixSemantics.Path
import Proofs.Upper.EvenMachine.Specification

/-! Read the completeness theorem in terms of the binary decoder and
the signed sum at each cut of the control path. -/

namespace VASS.Ordinary.PrefixSemantics

open EvenMachine

variable {d : ℕ}

def feasible (A : Instance d) (w : List (Arc d)) : Prop :=
  Controls A.graph A.source.pc w A.target.pc ∧
  (∀ u v, w = u ++ v → ∀ i, 0 ≤ (A.source.stock i : ℤ) + effect u i) ∧
  (∀ i, (A.target.stock i : ℤ) = (A.source.stock i : ℤ) + effect w i)

def acceptsWord (d : ℕ) (w : Word) : Prop :=
  ∃ (A : Instance d) (v : List (Arc d)),
    Binary.decodeInstance w = some ⟨d,A⟩ ∧ feasible A v

theorem accepts_iff (d : ℕ) (w : Word) :
    acceptsWord d w ↔ language d w := by
  constructor
  · rintro ⟨A,v,hw,hv⟩
    exact ⟨A,(pack_eq A).trans (Binary.decode_canonical hw),v,run_iff.mpr hv⟩
  · rintro ⟨A,rfl,v,hv⟩
    exact ⟨A,v,decode_pack A,run_iff.mp hv⟩

theorem complete (hd : 6 ≤ d) (he : d % 2 = 0) :
    TapeTime (d/2) (acceptsWord d) ∧ ManyOneHard (d/2) (acceptsWord d) := by
  rw [show acceptsWord d = language d from funext fun w => propext (accepts_iff d w)]
  exact even_complete d hd he

/-- One machine and coefficient precede the instance and dimension.
Both bounds use the binary instance size with all update coordinates. -/
theorem common_bound :
    ∃ (q c : ℕ) (M : TapeMachine q),
    ∀ (d : ℕ) (A : Instance d), 6 ≤ d → d % 2 = 0 →
      let t := F (d/2) ((F 2)^[c] (A.size+c))
      ∃ b : Bool, M.answers (Binary.encodeInstance A) t b ∧
        ((∃ v, feasible A v) ↔ b = true) ∧
        ((∃ v, feasible A v ∧ v.length ≤ t) ↔ b = true) := by
  obtain ⟨q,c,M,hM⟩ := uniform_bounds
  refine ⟨q,c,M,fun d A hd he => ?_⟩
  obtain ⟨hs,b,hb,hr⟩ := hM d A hd he
  rw [pack_eq] at hb
  refine ⟨b,hb,?_,?_⟩
  · simpa only [Reachable,run_iff,feasible] using hr
  · simpa only [Short,run_iff,feasible] using hs.symm.trans hr

end VASS.Ordinary.PrefixSemantics
