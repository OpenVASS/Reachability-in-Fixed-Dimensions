import Statements.ScanHeights
import Proofs.Upper.ScanBatch.Theorem
import Proofs.Upper.Accounting.Uniform

namespace VASS.Ordinary.Raw.Terminal

open Bounds Function Linear Linear.Ordered Linear.Grouping

variable {d k r X Y L M B E U h n : ℕ} {Z : ScanTask d}

theorem batchLength_mono (d : ℕ) (h : k ≤ r) : batchLength d k ≤ batchLength d r :=
  Nat.mul_le_mul (Scan.width_mono _ (Nat.mul_le_mul_left _ h))
    (Scan.width_mono _ (Nat.mul_le_mul_right _ h))

theorem batch_length : ∃ b, ∀ d k r, k ≤ r → batchLength d k + 1 ≤ elementary b (d+r) := by
  let s (x : ℕ × ℕ) := x.1+x.2
  have hs := elementary_start s
  have hd : Within (elementaryFamily s) Prod.fst := hs.lower fun _ => Nat.le_add_right ..
  have hr : Within (elementaryFamily s) Prod.snd := hs.lower fun _ => Nat.le_add_left ..
  have hf := ((Within.const 4).mul hd).add (.const 8)
  have ha := hf.pow ((hd.add hd).mul hr)
  have hc := (hd.add hd).mul (StockPath.contactBound hd)
  obtain ⟨b,hb⟩ := (ha.mul (hf.pow (hr.mul hc))).add (.const 1)
  exact ⟨b,fun d _ r h => (Nat.succ_le_succ (batchLength_mono d h)).trans (hb (d,r))⟩

theorem ScanTask.Drop.enlarge (h₀ : Z.Drop X) (hx : X ≤ Y) : Z.Drop Y := by
  rcases h₀ with h' | ⟨A,hA,he⟩
  · exact .inl (h'.enlarge hx)
  exact .inr ⟨A,hA.relax hx le_rfl hx,he⟩

theorem ScanTask.Full.enlarge (h₀ : Z.Full L X Y U M E) (hu : U ≤ B) :
    Z.Full L X Y B M E := by
  obtain ⟨A,hA,h⟩ := h₀
  exact ⟨A,hA.relax le_rfl le_rfl hu,h⟩

end VASS.Ordinary.Raw.Terminal
