import Proofs.Upper.RangeService.List
import Proofs.Upper.RangeService.Fixed
import Proofs.Upper.FreeSelection.Choice

/-! Convert an entire half-open range at once. The two exterior cuts
are flexible, including on the empty word. No scale request is spent. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d P a b c i j k h B K L N n M : ℕ} {G : List (Arc d)} {C : Chunk d}
  {H : Space d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m u v : List (Stock d)} {T W : Finset (Fin d)} {x y : Stock d} {α β : ℝ}

theorem easy_service (hk : B*k ≤ M) (hs : Visits G C a b cs)
    (hp : Ledger.Paid T x (moves cs)) (he : Easy T B x cs)
    (hr : SmallerPieces G C T a b M h k (moves cs)) :
    ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G C T x i j M h (cs.length*M) (moves cs) := by
  intro i j hi hj hij
  by_cases hz : cs = []
  · subst cs
    exact Service.nil hij (fun _ hx => hp.start hx)
  have hab := hs.nonnil hz
  have ho := hs.source hab
  obtain ⟨n,hn,hu⟩ := easy_eases he
  have hu' := fixed_eases ho hp hu (show SmallerPieces G C T a (b-1+1) M h k (moves cs)
    by rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)])
  have h₀ := Nat.mul_le_mul_right k hn
  rw [Nat.mul_assoc] at h₀
  exact (hu'.mono hi (by omega)).relax le_rfl le_rfl
    (h₀.trans (Nat.mul_le_mul_left _ hk))

end VASS.Ordinary.Raw.Terminal.Outer
