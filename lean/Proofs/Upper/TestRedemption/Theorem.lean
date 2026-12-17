import Proofs.Upper.TestRedemption.Direction
import Proofs.Upper.OuterLetters.Geometry
import Proofs.Upper.FreshSigns.Line

/-! In width eight the same-rank branch on a proper subset can occur at
most once before a genuine rank loss. A single loss may require a reservation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}

theorem rank_card (H : Space d) (T : Finset (Fin d)) : rankOn H T ≤ T.card :=
  (Outer.full_on_support (Outer.projected_support H T)).1

theorem late_tests : LateTests := by
  intro d P B r k L s h U G H J C h₀ hd D K R hr
  have hq : rankOn K D = 3 := (rank_supported h₀.support).trans h₀.silent
  have hD : D.card ≤ 4 := by
    obtain ⟨hw,_,hj,_⟩ := h₀.coordinates hd
    unfold D
    omega
  have ht := Finset.card_lt_card hr
  have hrk := rank_card K R
  by_cases hl : rankOn K R ≤ 1
  · left
    refine ⟨?_,by simpa only [Rank.charge,if_pos (Or.inl hl)] using hl⟩
    by_cases hz : rankOn K R = 0
    · exact .inr (.inl hz)
    obtain ⟨a,_,ha,hs⟩ := h₀.signs
    have hs' : Available R (liftMark a) := ⟨hs.1,fun i hi => hs.2 i (hr.1 hi)⟩
    exact .inr (.inr (positive_line ha hs' (by omega)))
  by_cases he : rankOn K R = 2
  · exact .inr (.inl ⟨he,hidden_direction K R D hr.1 (by omega),
      by rw [he]; decide,by rw [he]; decide⟩)
  refine .inr (.inr ⟨by omega,by omega,by omega,(rank_iff hr.1).mp (by omega),?_⟩)
  intro T hT
  have := Finset.card_lt_card hT
  exact (rank_card K T).trans_lt (by omega)

end VASS.Ordinary.Raw.Terminal.Redemption
