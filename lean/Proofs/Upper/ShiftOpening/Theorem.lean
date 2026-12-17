import Proofs.Upper.ShiftOpening.Approximation
import Proofs.Upper.StockShare.Distance

/-! A single elementary error works for every projected subset. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {r : ℕ}
variable {P B k L M s t h U E : ℕ} {G : List (Arc d)} {J W : Finset (Fin d)}
    {C : Chunk d} {X : Stocking d}

namespace Shift

def radius (d L U : ℕ) := L+L*L + cost d (L*L) (U+(L+L*L))

theorem budget (b e : ℕ) : ∃ f, ∀ d L U, d ≤ L →
    radius d L U + (elementary e (L+U) + radius d L U) * elementary b (L+U)
      ≤ elementary f (L+U) := by
  open Framed in
    let x (p : Data) := p.L+p.B
    have h := elementary_start x
    have hl : Bounds.Within (elementaryFamily x) Data.L := h.lower fun _ => Nat.le_add_right ..
    have hu : Bounds.Within (elementaryFamily x) Data.B := h.lower fun _ => Nat.le_add_left ..
    have hd : Bounds.Within (elementaryFamily x) Data.d := hl.lower Data.h
    have hm := ((hd.add (.const 1)).mul ((hl.mul hl).add (.const 1))).pow hd
    have ha := hl.add (hl.mul hl)
    have ht := hu.add ha
    have hr := ha.add (ht.add (hd.mul (hm.mul ht)))
    obtain ⟨f,hf⟩ := hr.add (((h.elementary e).add hr).mul (h.elementary b))
    exact ⟨f,fun d L U hd => hf ⟨d,L,U,hd⟩⟩

end Shift

theorem shift_opening : ShiftOpening := by
  intro b e
  obtain ⟨f,hf⟩ := Shift.budget b e
  refine ⟨f,?_⟩
  intro d P r k L s h U G H J C hd hu hp hg hk hl
  have hs := Shift.small_cycles hp hg hl.letters.1
  have hx := hl.level [] C.word C.start rfl (.nil _)
  obtain ⟨z,hz,hb⟩ := Shift.approximate hs hk (hl.actual.trans hl.projected.symm) hx
    (fun i hi => (hl.good.entry i hi).trans hu)
  obtain ⟨a,ha,ha',hpos⟩ := hl.signs
  have ha'' := ha.mono (elementary_mono b (Nat.add_le_add_left hu L))
  obtain ⟨y,hy,hbound⟩ := Shift.pad hz hb ha'' ha' hpos (elementary e (L+U))
  refine ⟨y,hy,?_,fun T => Represents.zero ⟨y,hy,fun _ _ => rfl⟩⟩
  intro i hi
  exact ⟨(hbound i hi).1,(hbound i hi).2.trans
    (add_le_add le_rfl (Nat.cast_le.mpr (hf d L U hd)))⟩

end VASS.Ordinary.Raw.Terminal.Redemption
