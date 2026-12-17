import Proofs.Upper.ReadingSections.Numbers
import Proofs.Upper.ReadingFloor.Boundaries

/-! Only the opening and the entrance to the last complete section require the floor. The high readings come from the unmodified last section. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem section_bound : SectionBound := by
  obtain ⟨z,hz⟩ := boundary_floor
  refine ⟨z,?_⟩
  intro d P a b L M n K B F j G C H T S J x us vs A α s U D y hg hs hv hY hp
    ht hj hx hy hfuture
  have h₀ : s 0 ≤ openingFloor z d L A := by
    rw [floor_value]
    exact Tuning.width ht 0 (Nat.zero_le _)
  have hf : ∀ ws, ws <+: us++vs → mass S (x+(moves ws).sum) ≤ openingFloor z d L A →
      ∀ i ∈ T \ S, openingFloor z d L A ≤ (x+(moves ws).sum) i :=
    hz G C H T S x (us++vs) A (s 0) hg hs hv hY.start hx hp hY.floor
  rw [floor_value] at hf h₀
  apply section_numbers ht hj.le _ _ _ hfuture
  · simpa using hf [] List.nil_prefix (by simpa using hx.low.trans h₀)
  · exact hf us (List.prefix_append ..) (hy.low.trans h₀)
  intro i hi
  have hmv : moves us <+: moves (us++vs) := by
    rw [moves_append]
    exact List.prefix_append _ _
  exact (le_mass hi (fun j hj => hp _ hmv j hj)).trans (hY.cap _ hmv)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
