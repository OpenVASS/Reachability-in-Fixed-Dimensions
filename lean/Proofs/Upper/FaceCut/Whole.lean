import Proofs.Upper.FaceCut.Clip

/-! Expose one mark per visit and retain the old boundaries between
successive visits. Coarsening leaves the stock at every old boundary
unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem expose_visits (h : Visits G C a j cs) (hp : PoolsAt G C cs)
    (V : Space d) (T : Finset (Fin d)) (β : ℝ) (x : Stock d) :
    ∃ ds : List (Visit d P), Visits G C a j ds ∧ PoolsAt G C ds ∧
      Coarsens (moves cs) (moves ds) ∧ ds.length ≤ 2*cs.length ∧ Exposed V T β x ds := by
  induction h generalizing x with
  | nil => exact ⟨[],.nil _,PoolsAt.nil,.nil,le_rfl,.nil⟩
  | @cons D j cs hD _ ih =>
    obtain ⟨us,h₁,p₁,hc,hn,he⟩ := expose_one hD (hp D List.mem_cons_self) V T β x
    obtain ⟨vs,h₂,p₂,hd,hl,hv⟩ := ih hp.drop (x+(moves us).sum)
    refine ⟨us++vs,h₁.append h₂,p₁.append p₂,?_,?_,he.append hv⟩
    · rw [moves_append,moves_cons]
      exact hc.append hd
    rw [List.length_append,List.length_cons]
    omega

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
