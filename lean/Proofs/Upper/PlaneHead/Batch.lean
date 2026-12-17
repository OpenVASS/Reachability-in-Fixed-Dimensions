import Statements.PlaneScan
import Statements.PlaneBatch
import Proofs.Upper.NestedBatch.Join

/-! Reserve the same band for the full list of visits and any lower
obligation. The only extra input at the top is the single-visit
window, which has no restriction on the ambient width. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping Pair

variable {d n L U X N a b c f g p q r k m h z t Y M : ℕ} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d} {Z : ScanTask d} {Q : ℕ → ℕ → Prop}

theorem base_window : ∃ b c g, ScanWindow 4 2 b c g := by
  obtain ⟨c,hc⟩ := rank_scan
  obtain ⟨g,hg⟩ := Outer.request_budget 0
  refine ⟨0,c,g,?_⟩
  intro d a n L U l P e j A T R p q z hd hn he _ ht hj hl hs hT hR hk h hq B _
  have hcost : scanCost d ≤ h :=
    (Nat.mul_le_mul_left (d+d) (show StockPath.contactCost d ≤ Outer.requestWidth d 0 n by
      unfold Outer.requestWidth;omega)).trans (hg d n hn).2.2
  obtain ⟨⟨hused,hG,hJ,hP,_,_,_,_,_⟩,hdim⟩ := hj.1.prepare ht he (le_refl L)
  obtain ⟨x,y,hxy,hs'⟩ := hc j.visit A T j.active _ _ j.space L _ U R p q z 2 h hd hP hl hused
    hG hJ (j.left L) (j.right L) hs hT hk (Nat.succ_pos _) (.inl hdim) hR
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hcost z)) p).trans hq)
  exact .inr ⟨x,y,hxy,NestedWindows.fixed (fun hm hh hp => hp.relax hm hh le_rfl) hs'⟩

theorem defer_window (windows : ScanWindow r k b c g)
    (hd : d ≤ L) (hn : d ≤ n) (he : e.Fits L) (hc : e.cap ≤ n)
    (ho : j.tier ≠ .original) (hj : Good true r a P e L j)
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
  rcases windows P e j A T R u v z hd hn he hc ho hj len' h' track hR hk hw hgap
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

theorem gather_windows (windows : ScanWindow r k b c g)
    (hd : d ≤ L) (hn : d ≤ n) (he : e.Fits L) (hc : e.cap ≤ n)
    (ho : ∀ i, (J i).tier ≠ .original) (hj : ∀ i, Good true r a P e L (J i))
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
    exact defer_window windows hd hn he hc (ho i) (hj i) (hv i) hk hR.monotone gap hu
      (fun h => low ⟨i,h⟩) (fun h => drop ⟨i,h⟩) h' i' j' t (h₁.trans hi) (hj'.trans h₂) hw
  obtain ⟨x,hx,hx',ok⟩ := Scales.gather h₃
    (fun i => deferred_shrinks _ _ _ _ _ hR.monotone (W i)) ask
  have hl := selectionCost.mono (le_refl f) (le_refl k) (le_refl 1)
    (Nat.add_le_add_left (hR.monotone hx) L)
  exact .inr ⟨x,hx'.trans_le (h₂.trans hp),ok,
    earlier.relax hs le_rfl (Nat.mul_le_mul_left _ hl) hl (hR.monotone hx')⟩

theorem pace_windows (b c g f w : ℕ) (hcf : c ≤ f) :
    ∃ a, ∀ r k, 2 ≤ k → ScanWindow r k b c g → Paced r k a f w := by
  let u := b+f
  obtain ⟨a,ha⟩ := joint_allowance u w
  obtain ⟨v,hv⟩ := joint_price a g
  refine ⟨v,?_⟩
  intro r k hk windows I fi d l L n z P e J Q hd hn he hc hi ho hj N hs hz hQ
  let h := elementary g n + 1
  have pos : 1 ≤ h := Nat.succ_pos _
  let m := jointSteps d (Fintype.card I) h z
  let R (i : ℕ) := (F k)^[a*h*i] (n+L+a)
  let U := R m + L
  have hx (i) : n+L+a ≤ R i := grow ..
  have hL (i) : L ≤ R i := by have := hx i;omega
  have allowance (i) := ha L k h (R i) hk pos (hL i) ((Nat.le_add_left ..).trans (hx i))
  have next (i) : R (i+1) = (F k)^[a*h] (R i) := by
    unfold R
    rw [Nat.mul_succ,Nat.add_comm _ (a*h),iterate_add_apply]
  have hR : StrictMono R := strictMono_nat_of_lt_succ fun i =>
    (allowance i).1.trans_eq (next i).symm
  have gap (i) : elementary b (L+R i) < R (i+1) := by
    obtain ⟨M,hm,_,ht⟩ := (allowance i).2.2
    have hM : M < twoCalls k M := (F_ge k M).trans (le_F k _)
    exact ((selectionCost.pad hk pos (Nat.le_add_right ..)).trans hm).trans_lt
      (hM.trans_le ((le_max_right ..).trans (ht.trans (next i).ge)))
  have hN : R (m+1) ≤ N := hv d _ n k L z hn hi hz
  have hE : selectionCost c k h (L+U+U) ≤ N :=
    (selectionCost.mono (show c ≤ u by unfold u; omega) le_rfl le_rfl le_rfl).trans
      ((allowance m).2.1.trans ((next m).ge.trans hN))
  have hU : U ≤ N := by
    have := selectionCost.ge c k h (L+U+U)
    omega
  rcases gather_windows windows hd hn he hc ho hj hk hR (hL 0) gap hs hQ
      ((Nat.le_add_right ..).trans hU) with ⟨i,low⟩ | ⟨i,drop⟩ | ⟨x,lt,jobs,earlier⟩
  · exact .inl ⟨i,low.mono hU⟩
  · exact .inr (.inl ⟨i,drop.enlarge hU⟩)
  obtain ⟨M,hm,hm',ht⟩ := (allowance x).2.2
  have hy := ht.trans (next x).ge
  have hp : R x ≤ selectionCost u k h (L+R x) :=
    (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..))
  have hn' := (show n ≤ R x by have := hx x;omega).trans hp
  exact .inr (.inr ⟨M,(hL x).trans (hp.trans hm),hy.trans ((hR.monotone
    (Nat.succ_le_succ lt.le)).trans hN),join_calls hs hU hE hcf hy hm hm' (hi.trans hn')
      (hz.trans (Nat.mul_le_mul hn' hn'))
      (selectionCost.mono (by unfold u;omega) le_rfl le_rfl le_rfl)
      (selectionCost.mono (Nat.le_add_left ..) le_rfl pos le_rfl) jobs earlier⟩)

theorem Paced.internal (hc : Paced r k a f b) : NestedPaced false r k a f b := by
  intro I fi d v X n z P e J Q _ hd hn he hcap hi ho hj
  exact hc P e J Q hd hn he hcap hi ho (fun i => ⟨(hj i).1,by simp⟩)

theorem batches (h : Scans) : Batches := by
  intro w
  obtain ⟨b,c,g,hc⟩ := h
  obtain ⟨u,v,y,hv⟩ := base_window
  obtain ⟨a,ha⟩ := pace_windows b c g (c+v) w (Nat.le_add_right ..)
  obtain ⟨l,hl⟩ := pace_windows u v y (c+v) w (Nat.le_add_left ..)
  have base : Paced 4 2 l (c+v) w := hl _ _ le_rfl hv
  refine ⟨c+v,a,l,base.internal,base,?_⟩
  intro k hk
  have next : Paced (2*k) k a (c+v) w := ha _ k (by omega) (hc k hk)
  exact ⟨next.internal,next⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
