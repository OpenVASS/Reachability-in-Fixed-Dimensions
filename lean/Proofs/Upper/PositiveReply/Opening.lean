import Statements.PositiveReply
import Proofs.Upper.RankSelection.Theorem

/-! Shift the entry into the silent space, using the supplied small
description of the frame. No equality of projected images is needed. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}
variable {U E F₀ : ℕ} {J : Finset (Fin d)}

def radius (d L U : ℕ) : ℕ := L+L*L + Shift.cost d (L+L*L) (U+(L+L*L))

theorem adjustment (b e : ℕ) : ∃ f, ∀ d L U, d ≤ L →
    radius d L U + (elementary e (L+U) + radius d L U) * elementary b (L+U)
      ≤ elementary f (L+U) := by
  open Framed in
    let x (p : Framed.Data) := p.L+p.B
    have h := elementary_start x
    have hl : Bounds.Within (elementaryFamily x) Framed.Data.L := h.lower fun _ => Nat.le_add_right ..
    have hu : Bounds.Within (elementaryFamily x) Framed.Data.B := h.lower fun _ => Nat.le_add_left ..
    have hd : Bounds.Within (elementaryFamily x) Framed.Data.d := hl.lower Framed.Data.h
    have ha := hl.add (hl.mul hl)
    have hm := ((hd.add (.const 1)).mul (ha.add (.const 1))).pow hd
    have ht := hu.add ha
    have hr := ha.add (ht.add (hd.mul (hm.mul ht)))
    obtain ⟨f,hf⟩ := hr.add (((h.elementary e).add hr).mul (h.elementary b))
    exact ⟨f,fun d L U hd => hf ⟨d,L,U,hd⟩⟩

theorem shifted (b e : ℕ) : ∃ f, ∀ {d L U : ℕ} (H : Space d) (C : Chunk d) (T : Finset (Fin d)),
    d ≤ L → SmallSpace H (L+L*L) → Level H (L+L*L) C.start.stock →
    (∀ i ∈ C.waiting, C.start.stock i ≤ U) →
    (∃ a : Stocking d, Linear.Bounded (elementary b (L+U)) a ∧
      liftMark a ∈ silentSpace H C.waiting ∧ Available T (liftMark a)) →
    ∃ x ∈ silentSpace H C.waiting, ∀ i ∈ T,
      opening C (elementary e (L+U)) i ≤ x i ∧ x i ≤ opening C (elementary f (L+U)) i := by
  obtain ⟨f,hf⟩ := adjustment b e
  refine ⟨f,?_⟩
  intro d L U H C T hd hs hl hw ha
  obtain ⟨z,hz,hb⟩ := Shift.approximate hs le_rfl rfl hl hw
  obtain ⟨a,ha,ha',hpos⟩ := ha
  obtain ⟨y,hy,hbound⟩ := Shift.pad hz hb ha ha' hpos (elementary e (L+U))
  refine ⟨y,hy,?_⟩
  intro i hi
  exact ⟨(hbound i hi).1,(hbound i hi).2.trans
    (add_le_add le_rfl (Nat.cast_le.mpr (hf d L U hd)))⟩

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
