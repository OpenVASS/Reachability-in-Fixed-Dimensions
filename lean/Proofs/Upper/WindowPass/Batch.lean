import Proofs.Upper.WindowPass.Count
import Proofs.Upper.WindowPass.Request

/-! Reserve a cut for the whole family. If all requests are live,
intersect their windows and keep one adjacent pair of heights. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c g p q r k m : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem batch (windows : Windows top r k b c g) (mode : top = true → d = r+2)
    (hd : d ≤ L) (hn : d ≤ n) (he : e.Fits L) (hc : e.cap ≤ n)
    (ho : ∀ i, (J i).tier ≠ .original) (hj : ∀ i, Good top r a P e L (J i))
    (hk : 2 ≤ k) (hR : StrictMono R) (hL : L ≤ R 0)
    (gap : ∀ x, elementary b (L+R x) < R (x+1)) :
    let h := elementary g n + 1
    let m := steps d (Fintype.card I) h
    let U := R m + L
    let Z := fun i => (J i).task e L
    (∃ i, revoke (J i) L U) ∨ (∃ i, (Z i).Drop U) ∨
      ∃ x < m, ∀ i, ScanTask.offer L U c k h R (Z i) x (x+1) := by
  intro h m U Z
  have hv (i) : (Z i).Valid L (R 0) := ((hj i).1.prepare (ho i) he hL).1
  by_cases low : ∃ i, revoke (J i) L U
  · exact .inl low
  right
  by_cases drop : ∃ i, (Z i).Drop U
  · exact .inl drop
  let N := Scan.width d (Fintype.card I * h)
  rcases ScanTask.reserve hR hv N (Scan.width_pos ..) with hf | ⟨p,hp,hA⟩
  · exact .inl hf
  have hu : R (p+N) ≤ U := (hR.monotone hp).trans (Nat.le_add_right ..)
  have ask (i : I) : Scales.Request d p (p+N) h (ScanTask.offer L U c k h R (Z i)) := by
    obtain ⟨A,h'⟩ := hA i
    exact request windows mode hd hn he hc (ho i) (hj i) (hv i) hk hR.monotone gap hu
      (fun h => low ⟨i,h⟩) (fun h => drop ⟨i,h⟩) h'
  obtain ⟨x,_,hx,ok⟩ := Scales.gather le_rfl
    (fun i => ScanTask.offer_shrinks _ _ _ _ _ hR.monotone (Z i)) ask
  exact .inr ⟨x,hx.trans_le hp,ok⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
