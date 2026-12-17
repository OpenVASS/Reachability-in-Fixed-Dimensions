import Proofs.Upper.GapReserve.Theorem
import Proofs.Upper.FaceGrowth.Hold
import Proofs.Upper.RankEases.Basic

/-! Every piece keeps its old endpoints, movements, variation and position.
Only the retained tests may shrink. The number of pieces stays unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L u t n m : ℕ} {A B : ℝ} {b : Stock d}


namespace Held

theorem large_left (h : Held K T R (4*u) x p b) (hi : i ∈ T \ R) :
    u * travel T p ≤ b i ∧ u * travel T p ≤ x i - b i := by
  have hl := h.large _ hi
  have hr := h.left _ hi
  push_cast at hl hr
  constructor <;> linarith only [hl,hr]

theorem original (h : Held K T R t x p b) : FreeOrder (T \ R) x p := by
  intro i hi
  have hv := h.safe i hi
  rw [Pi.sub_apply] at hv
  linarith only [hv,h.nonneg (Finset.mem_sdiff.mp hi).1]

end Held

namespace HeldEases

theorem rankEases (h : HeldEases K T u x p n) : RankEases K T x p n := by
  induction h with
  | nil _ hx => exact .nil _ hx
  | cons hn hd hr hx hm hf _ hp _ ih => exact .cons hn hd hr hx hm hf hp ih

theorem append {k : ℕ} (hp : HeldEases K T u x p n)
    (hq : HeldEases K T u (x+p.sum) q k) : HeldEases K T u x (p++q) (n+k) := by
  induction hp with
  | nil => simpa using hq
  | cons hn hd hr hx hm hf hb hp _ ih =>
    rw [List.append_assoc,Nat.succ_add]
    rw [List.sum_append,← add_assoc] at hq
    exact .cons hn hd hr hx hm hf hb hp (ih hq)

end HeldEases

theorem reserve_pieces : ReservePieces := by
  obtain ⟨c,hc⟩ := gap_reserve
  refine ⟨c,?_⟩
  intro d L u t n H W T x p hs hu ht h
  induction h with
  | nil _ hx => exact .nil _ hx
  | @cons x p q n R hn hd hr hx hm hf hb hp hq ih =>
    rcases hb with he | ⟨ho,_⟩
    · exact .cons hn hd hr hx hm hf (.inl he) hp ih
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (travel_nonneg T p)
    have hp' := hf.restore (Preserves.refl _) hp
    obtain ⟨S,hS,b,hb⟩ := hc H W T R x p hs hd.1 hx hp' hu
      (fun _ hi => ht'.trans (ho _ hi))
    have hd' : S ⊂ T := ⟨hS.trans hd.1,fun h => hd.2 (h.trans hS)⟩
    exact .cons hn hd' ((rankOn_mono _ hS).trans_lt hr) hx hm hb.original
      (.inr ⟨b,hb⟩) (hp.sub hS) ih

end VASS.Ordinary.Raw.Terminal.Redemption
