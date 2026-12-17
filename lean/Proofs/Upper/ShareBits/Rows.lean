import Statements.ShareBits
import Proofs.Upper.VisitWord.Ranges
import Proofs.Upper.RetainStock.Account

/-! Each lifted linear budget decreases under a local replacement. The
same property holds after passing to part of a visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}
variable {I : Type} {A : I → Allowance d →ₗ[ℝ] ℝ}
    {a₀ a₁ a₂ : Allowance d} {σ ξ η ρ γ : ℝ}
variable {L : ℕ} {W : Letter d L} {C B : Visit d L} {cs ds : List (Visit d L)}
    {F : Letter d L → I → Allowance d →ₗ[ℝ] ℝ}
    {Ω : Finset (Refined d L I)}

theorem SoundRows.budget (h : SoundRows W A) (hp : Retain.Budget W p q) :
    BelowRows A (allowance q) (allowance p) := by
  let z := p.sum-q.sum
  let l := expense p - (expense q + variation z)
  have hl : 0 ≤ l := by
    apply sub_nonneg.mpr
    have hv := hp.2.2
    rw [expense_append,expense_cons,expense_nil,add_zero] at hv
    exact hv
  have he : allowance p = allowance q + (z,variation z) + ((0 : Stock d),l) := by
    apply Prod.ext
    · change p.sum = q.sum + (p.sum-q.sum) + 0
      abel
    change expense p = expense q + variation z + (expense p - (expense q + variation z))
    abel
  intro j
  rw [he,map_add,map_add]
  exact (le_add_of_nonneg_right (h.1 z hp.1 j)).trans (le_add_of_nonneg_right (h.2 l hl j))

theorem part_budget (hu : W.admits u.sum) (hv : W.admits v.sum) :
    Retain.Budget W (u++p++v) p := by
  have he : (u++p++v).sum - p.sum = (u++v).sum := by
    rw [List.sum_append,List.sum_append,List.sum_append]
    abel
  rw [Retain.Budget,he]
  constructor
  · rw [List.sum_append]
    exact Conic.add hu hv
  apply Preserves.trans (q:=p++(u++v)) _ ((Preserves.refl p).append (.single _))
  constructor
  · simp only [List.sum_append]
    ac_rfl
  · simp only [expense_append]
    exact le_of_eq (by ac_rfl)

theorem at_letter {G : List (Arc d)} {Z : Chunk d} {a b : ℕ}
    (hc : C.Valid G Z) (hp : OfferedList G Z a b p)
    (ha : C.first ≤ a) (hb : b ≤ C.last) : C.letter.admits p.sum :=
  hp.aggregate.trans fun _ ⟨_,hl,hr,ho⟩ =>
    hc.include_moves _ (ha.trans hl) (hr.trans hb) _ ho

theorem within_budget {G : List (Arc d)} {Z : Chunk d}
    (hc : C.Valid G Z) (hp : Retain.Budget C.letter C.moves (u++p++v))
    (hu : OfferedList G Z C.first C.last u) (hv : OfferedList G Z C.first C.last v) :
    Retain.Budget C.letter C.moves p :=
  hp.trans (part_budget (at_letter hc hu le_rfl le_rfl) (at_letter hc hv le_rfl le_rfl))

end VASS.Ordinary.Raw.Terminal.Redemption
