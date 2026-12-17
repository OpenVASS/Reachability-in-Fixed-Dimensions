import Statements.BandCost
import Proofs.Upper.BandLoop.Theorem
import Proofs.Upper.GroupTable.Growth
import Proofs.Upper.PowerCutoff.Degree

/-! A polynomial in the current endpoint with a single exponent
bounded in the original parameters. Taking powers is allowed only
when the exponent is independent of the endpoint. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Bounds Linear

variable {α : Type} {F : Family α} {D I J C L P R K H S : α → ℕ}
    {f g : α → ℕ → ℕ} {d i j c l a b m t k x y : ℕ}

def Poly (F : Family α) (f : α → ℕ → ℕ) :=
  ∃ A : α → ℕ, Within F A ∧ ∀ p m, Degree (m+2) (A p) (f p m)

namespace Poly

theorem fixed (h : Within F D) : Poly F (fun p _ => D p) :=
  ⟨D,h,fun p m => ⟨by omega,Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ m+2) _)⟩⟩

theorem const (x : ℕ) : Poly F (fun _ _ => x) := fixed (.const _)

theorem endpoint : Poly F (fun _ m => m) :=
  ⟨fun _ => 1,.const _,fun _ m => Degree.atom (by omega) (Nat.le_add_right m 2)⟩

theorem add (hf : Poly F f) (hg : Poly F g) :
    Poly F (fun p m => f p m + g p m) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨_,(hA.add hB).add (.const 1),fun p m => (ha p m).add (hb p m)⟩

theorem mul (hf : Poly F f) (hg : Poly F g) :
    Poly F (fun p m => f p m * g p m) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨_,hA.add hB,fun p m => (ha p m).mul (hb p m)⟩

theorem pow (hf : Poly F f) (hD : Within F D) :
    Poly F (fun p m => f p m ^ D p) := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨_,hA.mul hD,fun p m => (ha p m).pow le_rfl⟩

theorem chunk (hf : Poly F f) (hD : Within F D) :
    Poly F (fun p m => Linear.chunkSize (D p) (f p m)) := by
  have hk := (((Poly.const 2).mul hf).add (.const 1)).pow hD
  exact hk.mul ((((Poly.const 2).mul ((hk.add (.const 1)).mul hf)).add (.const 1)).pow hD)

theorem power (hf : Poly F f) (hc : Within F C) :
    Poly F (fun p m => Edits.power (C p) (f p m)) := by
  have h := hc.add ((Within.const 2).mul hc)
  exact (((Poly.fixed h).add hf).add (.const 2)).pow ((h.add (.const 2)).pow (.const 16))

end Poly

end VASS.Ordinary.Travel.Pricing.Tiles
