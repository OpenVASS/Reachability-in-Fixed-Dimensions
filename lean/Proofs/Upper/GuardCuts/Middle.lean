import Proofs.Upper.BoostPorts.Theorem
import Proofs.Upper.Reversible.Limited

namespace VASS.Ordinary.Raw.Cut

open Chain Journey
variable {d L D F E M N B t n : ℕ}
    {G H u v w : List (Arc d)} {x y z : Config d}
    {J K : Journey d} {S : Finset (Fin d)}
    {i j : Fin d} {π : Price d}

open Bounds

def middle (t L : ℕ) := (compareBound L+1)*elementary t L+L+6

def extra (t L : ℕ) :=
  2*(compareBound L+L+4)+middle t L+2*(L+8)

theorem less (t : ℕ) : ∃ c, ∀ L, extra t L ≤ elementary c L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₂ := h.mul h
  have h₃ := h₂.mul h
  have h₀ : Within (elementaryFamily id) compareBound := (h₂.add h₂).add (h.mul (h₃.add h₃))
  have hm : Within (elementaryFamily id) (middle t) :=
    ((((h₀.add (.const 1)).mul (h.elementary t)).add h).add (.const 6))
  exact (((Within.const 2).mul ((h₀.add h).add (.const 4))).add hm).add
    ((Within.const 2).mul (h.add (.const 8)))

def Middle (t : ℕ) : Prop :=
  ∀ {d : ℕ} (J : Journey d) (L : ℕ) (π : Price d), d ≤ L → Served L J →
    cycleRank J.graph ≤ 3 → π.Proper J.graph →
    0 < π.level J.start → π.level J.finish < compareBound L →
    HasPorts J (middle t L)

theorem middle_exists : ∃ t, Middle t := by
  obtain ⟨t,ht⟩ := Price.literal
  refine ⟨t,?_⟩
  intro d J L π hd h hk hp hx hy
  have he := ht _ _ _ _ _ _ hd h.length h.updates hk hp h.run
  have hm : π.total J.start J.finish + 1 ≤ compareBound L+1 := by
    unfold Price.total
    omega
  unfold middle
  exact Flat.ports he h.updates hd (by omega)
    ((Nat.mul_le_mul_right _ hm).trans (by omega)) (by omega)

end VASS.Ordinary.Raw.Cut
