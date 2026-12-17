import Proofs.Upper.SelectionBands.Request

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d r k p q a b L U B N V E X Y h n c z : ℕ} {Z : ScanTask d}
    {R : ℕ → ℕ} {A : Middle d} {I : Type} [Fintype I] {Zs : I → ScanTask d}

namespace ScanTask

theorem batch :
    ∃ a, ∀ {I : Type} [Fintype I] {d : ℕ} (Z : I → ScanTask d) (L r k : ℕ) (R : ℕ → ℕ),
      d ≤ L → StrictMono R → 2 ≤ r → 1 ≤ k → (∀ i, (Z i).Valid L (R 0)) →
      (∀ i, (Z i).Suitable r k) →
      let n := batchLength d (Fintype.card I)
      let U := R n + L
      (∃ i, (Z i).Drop U) ∨ ∃ x < n, ∀ i, offer L U a r k R (Z i) x (x+1) := by
  obtain ⟨a,h⟩ := offer_request
  refine ⟨a,?_⟩
  intro I fi d Z L r k R hd hR hr hk hv hZ n U
  by_cases he : ∃ i, (Z i).Drop U
  · exact .inl he
  let N := Scan.width d (Fintype.card I * scanCost d)
  rcases reserve hR hv N (Scan.width_pos ..) with hf | ⟨p,hp,hA⟩
  · exact (he hf).elim
  have hu : R (p+N) ≤ U := (hR.monotone hp).trans (Nat.le_add_right ..)
  have hs (i : I) : Scales.Request d p (p+N) (scanCost d) (offer L U a r k R (Z i)) := by
    obtain ⟨A,h'⟩ := hA i
    exact h hd hR.monotone hu hr hk (hv i) (hZ i) (fun e => he ⟨i,e⟩) h'
  obtain ⟨x,_,hx,hx'⟩ := Scales.gather le_rfl (fun i => offer_shrinks _ _ _ _ _ hR.monotone (Z i)) hs
  exact .inr ⟨x,hx.trans_le hp,hx'⟩

end ScanTask
end VASS.Ordinary.Raw.Terminal
