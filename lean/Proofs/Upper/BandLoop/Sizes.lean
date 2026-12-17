import Statements.BandLoop
import Proofs.Upper.BandEdit.Theorem

/-! Parameter choices in one step of the loop. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Shorten
open scoped Classical

variable {d k i j h t p q r L M R B H m n P N C l s x y α β : ℕ}
    {S : Finset (Fin d)} {E : Band} {u : Row d} {w : List (Arc d)} {Z : ℕ → Band}
    {I K U : Type} {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U}

theorem precision_pos (d i j C L : ℕ) : 1 ≤ precision d i j C L := by
  unfold precision
  omega

theorem block_count (hs : 1 ≤ s) :
    1 ≤ blockCount d s L m l P R ∧ P*R ≤ blockCount d s L m l P R ∧
    s * (types d L m l * (P*R)) ≤ blockCount d s L m l P R := by
  have hb : P*R+1 ≤ blockCount d s L m l P R :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ hs)
  exact ⟨by omega,by omega,Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.le_succ _) (Nat.le_succ _))⟩

theorem discards (hb : s * bases d L m ≤ l)
    (hn : s * (types d L m l * (P*R)) ≤ n) :
    s * loss d L m l n P R ≤ 2 * (n*l) := by
  rw [loss,Nat.mul_add,Nat.mul_left_comm s n,← Nat.mul_assoc s _ l,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left n hb) (Nat.mul_le_mul_right _ hn)

theorem sized (hl : 1 ≤ L) (hs : 1 ≤ s) (hl' : l = blockSize d s L m)
    (hn : n = blockCount d s L m l P R) :
    (Band.mk L m l n P R s).Sized d := by
  subst n
  obtain ⟨h₁,h₂,h₃⟩ := block_count (d := d) (L := L) (m := m) (l := l)
    (P := P) (R := R) hs
  have hb : s * bases d L m + s * (m + L + 1) = l := by
    rw [← Nat.mul_add,hl',blockSize]
  exact ⟨hl,hs,(show s*(m+L+1) ≤ l by omega).trans (Nat.le_mul_of_pos_left _ h₁),
    Nat.mul_le_mul_right _ h₂,discards (show s * bases d L m ≤ l by omega) h₃⟩

theorem built (d i j C m : ℕ) (hl : 1 ≤ L) : (buildBand d i j C L m).Priced d i j C :=
  ⟨sized hl (precision_pos d i j C L) rfl rfl,le_rfl,rfl,rfl⟩

theorem priced (d i j C t : ℕ) (hl : 1 ≤ L) :
    (series d i j C L t).Priced d i j C := by
  cases t <;> rw [series] <;> exact built _ _ _ _ _ hl

theorem edge_eq (d i j C L t : ℕ) : (series d i j C L t).edge = L := by
  cases t <;> rfl

theorem scale_eq (d i j C L t : ℕ) : (series d i j C L t).scale = precision d i j C L := by
  cases t <;> rfl

theorem separation (d i j C : ℕ) (hl : 1 ≤ L) (ht : s < t) :
    (series d i j C L s).top ≤ (series d i j C L t).low := by
  have hm : StrictMono (fun t => (series d i j C L t).low) :=
    strictMono_nat_of_lt_succ fun t => (priced d i j C t hl).sized.top
  exact hm.monotone ht

end VASS.Ordinary.Travel.Pricing.Tiles
