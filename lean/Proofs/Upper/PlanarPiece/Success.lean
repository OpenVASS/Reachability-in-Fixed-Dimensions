import Proofs.Upper.PlanarPiece.Cost

/-! Success places the whole list at the last cut. Grouping
preserves every paid stock and only decreases the expense. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}

namespace Piece

theorem success (hl : G.length ≤ L) (hv : BoundUpdates G L) (hs : OnSlot G A a b)
    (ho : OfferedList G A a b m) (hp : Ledger.Paid S x m) (ht : AllRaised G A T b)
    (hcap : L + visitCap d L L ≤ M) (hm : 1 ≤ M) :
    Service G A S x a b M T M m := by
  obtain ⟨J,u,v,hj,hu,he,rfl,rfl⟩ := hs
  obtain ⟨Q,hvalid,_⟩ := pool_segment hj (hj.length_le.trans hl)
    (fun _ h => hv _ (hj.sub h)) hu he ho
  let D : Visit d L := ⟨u.length,u.length+J.word.length,Q,m⟩
  have hd : Visits G A D.first (D.last+1) [D] := .cons hvalid (.nil _)
  have heq : moves [D] = m := by simp [D]
  have hp' : Ledger.Paid S x (moves [D]) := heq.symm ▸ hp
  have hc := Alphabet.Cover.pooled hd ht hd.coarsens.2
    (paid_coarsen hd.coarsens.1 hp') hcap hm hd.coarsens.1.preserves
  have h := hc D.first D.last le_rfl le_rfl hvalid.order
  rwa [heq,List.length_singleton,one_mul] at h

theorem bisect (h : k+1 ≤ n) (he : p + Scan.width d (n+z) ≤ q) :
    ∃ j, WindowLeft d p q z p j ∧ j + Scan.width d (k+z) ≤ q := by
  let j := p + Scan.width d (k+z)
  have hj : j + Scan.width d (k+z) ≤ q := StockPath.bisect d p q _
    ((Nat.add_le_add_left (Scan.width_mono d (by omega : k+z+1 ≤ n+z)) _).trans he)
  exact ⟨j,⟨le_rfl,(Nat.le_add_right ..).trans hj,Nat.add_le_add_left
    (Scan.width_mono _ (Nat.le_add_left ..)) _⟩,hj⟩

end Piece
end VASS.Ordinary.Raw.Terminal.Outer
