import Proofs.Upper.FaceCut.Ask
import Proofs.Upper.FaceCut.Transport

/-! On unmarked intervals the rank drops to at most one on every
nontrivial piece. All sites can be selected at any prescribed height. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem plain_request : PlainRequest := by
  obtain ⟨c,hc⟩ := down_rank
  obtain ⟨g,hg⟩ := spare_omit
  refine ⟨c,g,?_⟩
  intro d P L M b a j i k e G C H T x cs A μ τ V hb _ hs ht hz hl hv hm hw hy hp hn
  let F := (2*M+1)*b
  have hF : 1 ≤ F := Nat.mul_pos (by omega) hb
  let t := elementary c (d+L)*F+1
  obtain ⟨n,hcount,he⟩ := hg H C.waiting T x (moves cs) A M t (Nat.succ_pos _)
    hs (by change 0 < rankOn V T; omega) hy.start hy.space hy.nonneg hp hy.floor hy.travel
  have hdown := hc H C.waiting T (A/b) hs ht hF
  apply ask_plain
  intro u v
  apply fixed_cover hw hp
  intro h hj
  have hservice := select_down (h := h) hdown (hl u) (hv u) hz he hp (hw.source hj)
    (hy.marked.plain hn) (hy.ratio hb)
  exact hservice.relax le_rfl le_rfl ((Nat.mul_le_mul_right _ hcount).trans (hm u))

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
