import Proofs.Upper.LinearMargin.Budget
import Statements.Trim

namespace VASS.Ordinary.Raw.Reward

open Chain Rounding
variable {d m L M N B D E F K T X H p q r : ℕ} {J : Journey d}
    {G W w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Chart d} {σ : ℤ} {z : Row d}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y : Config d}

open Linear Interior

namespace Trim

def cost (L : ℕ) := L + L*L + L*(L*L*2)

theorem reserve (hm : m ≤ L) (hc : Catalogue G C) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) (hw : Walk G x.pc W y.pc) (hW : W.length ≤ L)
    (hu : Walk G x.pc u x.pc) (hX : 0 < X) (hU : u.length ≤ X) (hq : q ≤ X)
    (hn : Balance C W x y n) (hr : ∀ t, u.length + q ≤ n t)
    (he : ∀ i, ((y.stock i : ℤ) - x.stock i - (N : ℤ)*z i).natAbs ≤ X*L) :
    ∃ r : Fin m → ℕ, (∀ i, (volume C r i - (N : ℤ)*z i).natAbs ≤ X*cost L) ∧
      ∀ i, volume C n i = effect u i + volume C (fun _ => q) i + volume C r i := by
  obtain ⟨a,ha,heq⟩ := hc.closed hu
  let e := a + (fun _ => q)
  let r := n - e
  have hh : e+r = n := by
    funext t
    exact Nat.add_sub_of_le ((Nat.add_le_add_right (ha t) _).trans (hr t))
  have hb : Bounded (2*X) e := by
    intro t
    change a t + q ≤ _
    have := ha t
    omega
  have hv' (i) : volume C n i = volume C e i + volume C r i := by
    rw [← volume_add,hh]
  refine ⟨r,fun i => ?_,fun i => ?_⟩
  · have h₁ := read_bound (fits_values hc hl hv i) hb
    rw [read_values,Fintype.card_fin] at h₁
    have h₂ := (effect_bound hw.subset i L (fun _ h => hv _ h i)).trans
      (Nat.mul_le_mul_right _ hW)
    have h₃ := h₁.trans (Nat.mul_le_mul_right _ hm)
    have h₄ := h₂.trans (Nat.le_mul_of_pos_left _ hX)
    have h₅ := he i
    have h₆ := hn i
    have h₇ := hv' i
    rw [show X*cost L = X*L + X*(L*L) + L*(L*L*(2*X)) by unfold cost;ring]
    omega
  · rw [hv',show e = a + (fun _ => q) from rfl,volume_add,heq]

end Trim
end VASS.Ordinary.Raw.Reward
