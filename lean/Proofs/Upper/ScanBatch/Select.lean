import Proofs.Upper.ScanBatch.Track

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered Linear.Grouping

variable {d l r X Y P D U L M B E K h s N a b : ℕ} {F : Journey d} {G w : List (Arc d)}
    {H : Space d} {J W V : Finset (Fin d)} {R : ℕ → ℕ}
    {T : Track d l} {C : Spine d l r} {A : Middle d} {c : ℕ → Row d} {t : List (Site d)}

namespace ScanTask

variable {Z : ScanTask d} {p q x y : ℕ}

def result (L U a b : ℕ) (R : ℕ → ℕ) (Z : ScanTask d) (x y : ℕ) :=
  Z.Full L (R x) (R y) U (elementary a (L+R x)) (elementary b (L+U))

theorem shrinks (L U a b : ℕ) (hr : Monotone R) (Z : ScanTask d) :
    Scales.Shrinks (result L U a b R Z) :=
  fun hx hy h => Full.relax h (hr hx) (hr hy) (elementary_mono a
    (Nat.add_le_add_left (hr hx) _)) le_rfl

/-- The graph-level scan is valid in any part of the scale interval
left by the first-hit comparisons. Its designation error can be
fixed uniformly using the ceiling of those comparisons. -/
theorem select :
    ∃ a b, ∀ {d L U p q : ℕ} {R : ℕ → ℕ} {Z : ScanTask d}
      {A : Middle d}, d ≤ L → Monotone R → R q ≤ U → Z.Valid L (R 0) →
      dimension Z.space ≤ 5 → ¬Z.Drop U →
      A.Cut Z.interval Z.left Z.right (R p) (R q) U →
      Scales.Request d p q (scanCost d) (result L U a b R Z) := by
  obtain ⟨a,b,h⟩ := rank_five_scan
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := (e.add e).elementary b
  refine ⟨a,c,?_⟩
  intro d L U p q R Z A hd hr hu hv hH hn hA u v z hp hq hw
  have h₀ : R u ≤ U := (hr ((Nat.le_add_right ..).trans (hw.trans hq))).trans hu
  have h' := hA.relax (hr hp) (hr hq) le_rfl
  have hs := hv.spans hn h' h₀
  obtain ⟨l,T,hl,hl',hk,ht⟩ := hv.track h' hs
  obtain ⟨x,y,hxy,hY⟩ := h _ _ _ _ _ _ _ _ _ _ R u v z hd hv.small hl' hv.used
    hv.space hv.supported hv.left hv.right h' ht hH hr hw
  have he : elementary b (L+R u+U) ≤ elementary c (L+U) :=
    (elementary_mono b (by omega : L+R u+U ≤ L+U+(L+U))).trans (hc (L+U))
  exact ⟨x,y,hxy,A,h'.relax (hr hxy.1) (hr hxy.2.1) le_rfl,hs,
    l,T,hl,hl',hk,ht,hY.relax le_rfl le_rfl he⟩

end ScanTask
end VASS.Ordinary.Raw.Terminal
