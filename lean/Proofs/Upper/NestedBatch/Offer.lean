import Statements.NestedBatch
import Proofs.Upper.NestedScan.Theorem

/-! A deferred scan carries its original track through all later
levels. The inherited predicate refers to the same final size and height. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c f g p q r k m h z t Y M : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d} {Z : ScanTask d} {Q : ℕ → ℕ → Prop}

theorem full_stable : Stable (fun M t => Z.Full L M t U M N) :=
  fun hm ht hh => hh.relax hm ht hm le_rfl

omit [Fintype I] in
theorem joint_stable {W : I → ScanTask d} (hs : Stable Q) :
    Stable (Joint W L U Q) :=
  fun hm ht hp => ⟨hs hm ht hp.1,fun i => full_stable hm ht (hp.2 i)⟩

def Deferred (L U c k h : ℕ) (R : ℕ → ℕ) (Z : ScanTask d) (x y : ℕ) :=
  let M := selectionCost c k h (L+R x)
  NestedWindows d c (k-1) (M*M) M (R y)
    (fun B t => Z.Full L B t U B (selectionCost c k h (L+U+U)))

theorem deferred_shrinks (L U c k h : ℕ) (hR : Monotone R) (Z : ScanTask d) :
    Scales.Shrinks (Deferred L U c k h R Z) := by
  intro x y x' y' hx hy h'
  have hm := selectionCost.mono (le_refl c) (le_refl k) (le_refl h)
    (Nat.add_le_add_left (hR hx) L)
  exact NestedWindows.relax h' full_stable le_rfl (Nat.mul_le_mul hm hm) hm (hR hy)

theorem defer_job (windows : NestedScan top r k b c g) (mode : top = true → d = r+2)
    (hd : d ≤ L) (hn : d ≤ n) (he : e.Fits L) (hc : e.cap ≤ n)
    (ho : j.tier ≠ .original) (hj : Good top r a P e L j)
    (hv : (j.task e L).Valid L (R 0)) (hk : 2 ≤ k)
    (hR : Monotone R) (gap : ∀ x, elementary b (L+R x) < R (x+1))
    (hu : R q ≤ U) (hl : ¬revoke j L U) (ht : ¬(j.task e L).Drop U)
    (ha : A.Cut j.visit (j.inlet L) (j.outlet L) (R p) (R q) U) :
    Scales.Request d p q (elementary g n + 1)
      (Deferred L U c k (elementary g n + 1) R (j.task e L)) := by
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
  refine ⟨x,y,hxy,?_⟩
  apply hscan.map
  intro M H hM hh hs'
  have hlower : R x ≤ M := (Nat.le_add_left ..).trans
    ((Nat.le_add_right ..).trans ((selectionCost.ge ..).trans hM))
  exact ⟨A,h'.relax ((hR hxy.1).trans hlower) (hh.trans (hR hxy.2.1)) le_rfl,hs,
    l,T,len,len',one,track,hs'.relax le_rfl le_rfl hcost⟩

theorem base_scan : ∃ b c g, NestedScan false 4 2 b c g := by
  obtain ⟨c,hc⟩ := rank_scan
  obtain ⟨g,hg⟩ := Outer.request_budget 0
  refine ⟨0,c,g,?_⟩
  intro d a n L U l P e j A T R p q z _ hd hn he _ ht hj hl hs hT hR hk h hq B _
  have hcost : scanCost d ≤ h :=
    (Nat.mul_le_mul_left (d+d) (show StockPath.contactCost d ≤ Outer.requestWidth d 0 n by
      unfold Outer.requestWidth;omega)).trans (hg d n hn).2.2
  obtain ⟨⟨hused,hG,hJ,hP,_,_,_,_,_⟩,hdim⟩ := hj.1.prepare ht he (le_refl L)
  obtain ⟨x,y,hxy,hs'⟩ := hc j.visit A T j.active _ _ j.space L _ U R p q z 2 h hd hP hl hused
    hG hJ (j.left L) (j.right L) hs hT hk (Nat.succ_pos _) (.inl hdim) hR
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hcost z)) p).trans hq)
  exact .inr ⟨x,y,hxy,NestedWindows.fixed Outer.scan_stable hs'⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
