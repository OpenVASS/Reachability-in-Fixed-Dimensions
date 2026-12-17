import Proofs.Upper.NestedBatch.Offer

/-! Reserve a band for all jobs. Let the inherited request spend its
tests first, then use the rest of the band for the new jobs. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c f g p q r k m h z t Y M : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d} {Z : ScanTask d} {Q : ℕ → ℕ → Prop}

def jointSteps (d l h z : ℕ) := bandLength d l * Scan.width d (z + l*h)

theorem gather_jobs (windows : NestedScan top r k b c g) (mode : top = true → d = r+2)
    (hd : d ≤ L) (hn : d ≤ n) (he : e.Fits L) (hc : e.cap ≤ n)
    (ho : ∀ i, (J i).tier ≠ .original) (hj : ∀ i, Good top r a P e L (J i))
    (hk : 2 ≤ k) (hR : StrictMono R) (hL : L ≤ R 0)
    (gap : ∀ x, elementary b (L+R x) < R (x+1))
    (hs : Stable Q) (hQ : NestedWindows d f k z L N Q) :
    let h := elementary g n + 1
    let m := jointSteps d (Fintype.card I) h z
    let U := R m + L
    let W := fun i => (J i).task e L
    R m ≤ N →
    (∃ i, revoke (J i) L U) ∨ (∃ i, (W i).Drop U) ∨
      ∃ x < m, (∀ i, Deferred L U c k h R (W i) x (x+1)) ∧
        let M := selectionCost f k 1 (L+R x)
        NestedWindows d f (k-1) (z*M) M (R (x+1)) Q := by
  intro h m U W hN
  have hv (i) : (W i).Valid L (R 0) := ((hj i).1.prepare (ho i) he hL).1
  by_cases low : ∃ i, revoke (J i) L U
  · exact .inl low
  right
  by_cases drop : ∃ i, (W i).Drop U
  · exact .inl drop
  let l := Scan.width d (z + Fintype.card I * h)
  rcases ScanTask.reserve hR hv l (Scan.width_pos ..) with hf | ⟨p,hp,hA⟩
  · exact .inl hf
  have hu : R (p+l) ≤ U := (hR.monotone hp).trans (Nat.le_add_right ..)
  obtain ⟨u,v,⟨h₁,h₂,h₃⟩,earlier⟩ := (NestedWindows.step hk).mp hQ R p (p+l)
    (Fintype.card I * h) hR.monotone ((hR.monotone hp).trans hN) le_rfl
  have ask (i : I) : Scales.Request d u v h (Deferred L U c k h R (W i)) := by
    obtain ⟨A,h'⟩ := hA i
    intro i' j' t hi hj' hw
    exact defer_job windows mode hd hn he hc (ho i) (hj i) (hv i) hk hR.monotone gap hu
      (fun h => low ⟨i,h⟩) (fun h => drop ⟨i,h⟩) h' i' j' t (h₁.trans hi) (hj'.trans h₂) hw
  obtain ⟨x,hx,hx',ok⟩ := Scales.gather h₃
    (fun i => deferred_shrinks _ _ _ _ _ hR.monotone (W i)) ask
  have hl := selectionCost.mono (le_refl f) (le_refl k) (le_refl 1)
    (Nat.add_le_add_left (hR.monotone hx) L)
  exact .inr ⟨x,hx'.trans_le (h₂.trans hp),ok,
    earlier.relax hs le_rfl (Nat.mul_le_mul_left _ hl) hl (hR.monotone hx')⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
