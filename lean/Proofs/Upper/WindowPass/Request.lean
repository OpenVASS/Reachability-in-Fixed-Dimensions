import Statements.WindowPass
import Proofs.Upper.RankPass.Theorem

/-! If the family has no drop or revocation, solve any one request
inside its current band. A later subwindow preserves the offer. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c g p q r k m : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d}

def revoke (j : Job d) (L U : ℕ) :=
  Low j.visit j.active (j.inlet L) (j.outlet L) U

theorem revoke.mono (h : revoke j L X) (hx : X ≤ U) : revoke j L U := by
  rcases h with ⟨i,hi,e⟩ | ⟨i,hi,e⟩
  · exact .inl ⟨i,hi,e.trans hx⟩
  exact .inr ⟨i,hi,e.trans hx⟩

theorem request (windows : Windows top r k b c g) (mode : top = true → d = r+2)
    (hd : d ≤ L) (hn : d ≤ n) (he : e.Fits L) (hc : e.cap ≤ n)
    (ho : j.tier ≠ .original) (hj : Good top r a P e L j)
    (hv : (j.task e L).Valid L (R 0)) (hk : 2 ≤ k)
    (hR : Monotone R) (gap : ∀ x, elementary b (L+R x) < R (x+1))
    (hu : R q ≤ U) (hl : ¬revoke j L U) (ht : ¬(j.task e L).Drop U)
    (ha : A.Cut j.visit (j.inlet L) (j.outlet L) (R p) (R q) U) :
    Scales.Request d p q (elementary g n + 1)
      (ScanTask.offer L U c k (elementary g n + 1) R (j.task e L)) := by
  intro u v z hp hq hw
  have h₀ := Scan.width_pos d (elementary g n+1+z)
  have h₁ : R u ≤ U := (hR (by omega : u ≤ q)).trans hu
  have h' := ha.relax (hR hp) (hR hq) le_rfl
  have hs := hv.spans ht h' h₁
  obtain ⟨l,T,len,len',one,track⟩ := hv.track h' hs
  have hgap := (gap u).trans_le (hR (by omega : u+1 ≤ v))
  rcases windows P e j A T R u v z mode hd hn he hc ho hj len' h' track hR hk hw hgap
    with low | ⟨x,y,hxy,hscan⟩
  · have hlow : revoke j L (elementary b (L+R u)) := low
    exact (hl (hlow.mono (hgap.le.trans ((hR hq).trans hu)))).elim
  have hcost := selectionCost.mono (le_refl c) (le_refl k) (le_refl (elementary g n + 1))
    (Nat.add_le_add_right (Nat.add_le_add_left h₁ L) U)
  exact ⟨x,y,hxy,A,h'.relax (hR hxy.1) (hR hxy.2.1) le_rfl,hs,l,T,len,len',one,track,
    hscan.relax le_rfl le_rfl hcost⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
