import Proofs.Upper.NestedBatch.Pass

/-! One fixed coefficient for all inherited calls, including those
immediately above the elementary base. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c f g p q r k m h z t Y M : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d} {Z : ScanTask d} {Q : ℕ → ℕ → Prop}

theorem nested_batches {D : ℕ → Prop} (h : ScanPairs D) : BatchPairs D := by
  intro w
  obtain ⟨b,c,g,hc⟩ := h
  obtain ⟨u,v,y,hv⟩ := base_scan
  obtain ⟨a,ha⟩ := nested_pass b c g (c+v) w (Nat.le_add_right ..)
  obtain ⟨l,hl⟩ := nested_pass u v y (c+v) w (Nat.le_add_left ..)
  exact ⟨c+v,a,l,hl _ _ _ le_rfl hv,fun k hk hd top =>
    ha top _ k (by omega) (hc k hk hd top)⟩

theorem batch_three : BatchThree := nested_batches scan_three

theorem batch_all (h : Outer.FurtherRequests) : BatchAll := nested_batches (scan_all h)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
