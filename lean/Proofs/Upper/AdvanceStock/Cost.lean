import Proofs.Upper.AdvanceStock.Small
import Proofs.Upper.FrameStore.Cost

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}
variable {E : ℕ}

open Ordinary

theorem gainBound.mono {k' : ℕ} (hk : k ≤ k') (hb : B ≤ N) :
    gainBound k B ≤ gainBound k' N := by
  unfold gainBound
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right hb _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hk))

theorem rayCost.mono {l : ℕ} (h : l ≤ n) : rayCost d l M ≤ rayCost d n M := by
  have h₁ := Nat.succ_le_succ h
  have h₂ := Nat.mul_le_mul_right d h₁
  have h₃ := Nat.mul_le_mul_left 2 h₂
  exact Nat.mul_le_mul h₁ (box_mono (Nat.add_le_add h₂ h₃) h₃ (Nat.mul_le_mul_right _ h₁))

theorem advance_bound {F : Bounds.Family I} {D N M : I → ℕ} (hd : Bounds.Within F D)
    (hn : Bounds.Within F N) (hm : Bounds.Within F M) :
    Bounds.Within F (fun i => gainBound (D i) (rayCost (D i) (N i) (M i))) := by
  have h := hn.add (.const 1)
  have hw := h.mul hd
  have hv := (Bounds.Within.const 2).mul hw
  have hb := Raw.Terminal.Framed.box_bound (hw.add hv) hv (h.mul (hm.add (.const 1)))
  exact ((h.mul hb).add (.const 2)).pow (hd.add (.const 1))

theorem advance_elementary :
    ∃ c, ∀ d n M, gainBound d (rayCost d n M) ≤ elementary c (d+n+M) := by
  let x (i : ℕ × ℕ × ℕ) := i.1 + i.2.1 + i.2.2
  have hs := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) (fun i => i.1) :=
    hs.lower fun i => by unfold x;omega
  have hn : Bounds.Within (elementaryFamily x) (fun i => i.2.1) :=
    hs.lower fun i => by unfold x;omega
  have hm : Bounds.Within (elementaryFamily x) (fun i => i.2.2) :=
    hs.lower fun i => by unfold x;omega
  obtain ⟨c,hc⟩ := advance_bound hd hn hm
  exact ⟨c,fun d n M => hc (d,n,M)⟩

end VASS.Linear.Ledger
