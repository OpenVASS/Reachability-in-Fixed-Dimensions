import Statements.SelectionBands
import Proofs.Upper.SelectionScan.Theorem
import Proofs.Upper.ScanHeights.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d r k p q a b L U B N V E X Y h n c z : ℕ} {Z : ScanTask d}
    {R : ℕ → ℕ} {A : Middle d} {I : Type} [Fintype I] {Zs : I → ScanTask d}

namespace Scales

theorem gather {P : I → ℕ → ℕ → Prop}
    (hn : p + Scan.width d (Fintype.card I*k) ≤ q)
    (hs : ∀ i, Shrinks (P i)) (h : ∀ i, Request d p q k (P i)) :
    ∃ x, p ≤ x ∧ x < q ∧ ∀ i, P i x (x+1) := by
  classical
  let l := (Finset.univ : Finset I).toList
  have hh := series l P (fun i _ => hs i) (fun i _ => h i)
  have he : l.length = Fintype.card I := by simp [l]
  obtain ⟨x,y,⟨hx,hy,hw⟩,hv⟩ := hh p q 0 le_rfl le_rfl (by rwa [he,Nat.add_zero])
  have ht := Scan.width_pos d 0
  exact ⟨x,hx,by omega,fun i => hs i le_rfl (by omega) (hv i (by simp [l]))⟩

end Scales

namespace ScanTask

def offer (L U a r k : ℕ) (R : ℕ → ℕ) (Z : ScanTask d) (x y : ℕ) :=
  Z.Full L (R x) (R y) U (selectionCost a r k (L+R x)) (selectionCost a r k (L+U+U))

theorem offer_shrinks (L U a r k : ℕ) (hr : Monotone R) (Z : ScanTask d) :
    Scales.Shrinks (offer L U a r k R Z) :=
  fun hx hy h => Full.relax h (hr hx) (hr hy)
    (selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left (hr hx) _)) le_rfl

theorem offer_request :
    ∃ a, ∀ {d L U p q r k : ℕ} {R : ℕ → ℕ} {Z : ScanTask d} {A : Middle d},
      d ≤ L → Monotone R → R q ≤ U → 2 ≤ r → 1 ≤ k → Z.Valid L (R 0) →
      Z.Suitable r k → ¬Z.Drop U → A.Cut Z.interval Z.left Z.right (R p) (R q) U →
      Scales.Request d p q (scanCost d) (offer L U a r k R Z) := by
  obtain ⟨a,h⟩ := selection_scan
  refine ⟨a,?_⟩
  intro d L U p q r k R Z A hd hR hu hr hk hv hZ hn hA u v z hp hq hw
  have h₀ : R u ≤ U := (hR ((Nat.le_add_right ..).trans (hw.trans hq))).trans hu
  have h' := hA.relax (hR hp) (hR hq) le_rfl
  have hs := hv.spans hn h' h₀
  obtain ⟨l,T,hl,hl',ht,ht'⟩ := hv.track h' hs
  obtain ⟨x,y,hxy,hY⟩ := h _ _ _ _ _ _ _ _ _ _ R u v z r k hd hv.small hl' hv.used
    hv.space hv.supported hv.left hv.right h' ht' hr hk
    (fun C hC => hZ C (.inl (h'.left.parts _ hC).2))
    (fun C hC => hZ C (.inr (h'.right.parts _ hC).2)) hR hw
  have he := selectionCost.mono (le_refl a) (le_refl r) (le_refl k)
    (Nat.add_le_add_right (Nat.add_le_add_left h₀ L) U)
  exact ⟨x,y,hxy,A,h'.relax (hR hxy.1) (hR hxy.2.1) le_rfl,hs,
    l,T,hl,hl',ht,ht',hY.relax le_rfl le_rfl he⟩

end ScanTask
end VASS.Ordinary.Raw.Terminal
