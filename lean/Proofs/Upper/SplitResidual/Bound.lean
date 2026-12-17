import Proofs.Upper.SplitResidual.Rays
import Proofs.Upper.AdvanceStock.Cost

/-! The extra form uses the sum of at most n bounded columns.
The number of variables and signed rows remains elementary. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Residual

open Ray

variable {J : Type} [Fintype J] {L : List (Form d J)} {z₀ a₀ b₀ c₀ : J → ℝ}


open Ordinary

def costBound (d n M : ℕ) :=
  d * rayCost d (n+1) ((n+1)*(M+1))

theorem rays (hL : L.length ≤ n) (hJ : Fintype.card J ≤ (n+1)*d)
    (hl : ∀ F ∈ L, Fits (M+1) F) (hz : ∀ j, 0 ≤ z₀ j) :
    ∃ B, d * ((L.length+1+1)*B) ≤ costBound d n M ∧
      Conic (Small (tests L z₀) B) z₀ := by
  let V := L.sum :: L
  let m := (n+1)*(M+1)
  let k := (n+1+1)*d
  let B := box (k+2*k) (2*k) ((n+1+1)*(m+1))
  have hv : V.length+1 ≤ n+1+1 := Nat.succ_le_succ (Nat.succ_le_succ hL)
  have hj : Fintype.card J ≤ k := hJ.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have ht : Fintype.card (Tests d V.length) ≤ 2*k :=
    (tests_card ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv))
  have hh : ∀ F ∈ V, Fits (m+1) F := by
    intro F hF i j
    apply le_trans _ (Nat.le_succ _)
    rcases List.mem_cons.mp hF with rfl|hF
    · exact (fits_sum hl i j).trans (Nat.mul_le_mul_right _ (hL.trans (Nat.le_succ _)))
    exact (hl _ hF i j).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h0 : Fits (m+1) (0 : Form d J) := by simp [Fits]
  have hw : Weak (tests L z₀) z₀ := matrix_paid hz (by intro u hu i hi; simp at hi)
  refine ⟨B,Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv),?_⟩
  apply rows (matrix_fits ∅ h0 hh z₀) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _ hw
  exact box_mono (Nat.add_le_add hj ht) ht (Nat.mul_le_mul_right _ hv)

theorem size : ∃ c, ∀ d n M, costBound d n M ≤ elementary c (d+n+M) := by
  let x (i : ℕ × ℕ × ℕ) := i.1 + i.2.1 + i.2.2
  have hs := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) (fun i => i.1) :=
    hs.lower fun i => by unfold x; omega
  have hn : Bounds.Within (elementaryFamily x) (fun i => i.2.1) :=
    hs.lower fun i => by unfold x; omega
  have hm : Bounds.Within (elementaryFamily x) (fun i => i.2.2) :=
    hs.lower fun i => by unfold x; omega
  have h := hn.add (.const 1)
  have hM := h.mul (hm.add (.const 1))
  have hv := h.add (.const 1)
  have hw := hv.mul hd
  have hr := (Bounds.Within.const 2).mul hw
  have hb := Raw.Terminal.Framed.box_bound (hw.add hr) hr (hv.mul (hM.add (.const 1)))
  obtain ⟨c,hc⟩ := hd.mul (hv.mul hb)
  exact ⟨c,fun d n M => hc (d,n,M)⟩

end Residual
end VASS.Linear.Ledger
