import Proofs.Upper.FaceCut.Whole
import Proofs.Upper.FaceCut.Pass

/-! One choice of floor and one mark width suffice for the entire
word. The number of visits at most doubles. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem face_cut : FaceCut := by
  intro d P a j L M b G C H T x cs A V _ hg hv hp hn hx hpaid ha hf ht
  obtain ⟨α,hα,hmin,ht',hcap⟩ := choose_floor ha hf ht
  obtain ⟨ds,hd,pp,hc,hl,hm⟩ := expose_visits hv hp V T (α/b) x
  obtain ⟨h₁,h₂,h₃⟩ := pass_bounds hc hmin ht' hcap
  exact ⟨α,hα,ds,hd,pp,hc,hl,paid_coarsen hc hpaid,hl.trans (Nat.mul_le_mul_left 2 hn),
    hx,hα,h₁,h₂,h₃,visits_space hg hd,hm⟩

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
