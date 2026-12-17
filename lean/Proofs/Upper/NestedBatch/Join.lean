import Proofs.Upper.NestedBatch.Price

/-! At a common window, increase every budget to the new value
and pass one predicate to the next pair of ranks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c f g p q r k m h z t Y M : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d} {Z : ScanTask d} {Q : ℕ → ℕ → Prop}

theorem join_calls {W : I → ScanTask d} {V H x : ℕ}
    (hs : Stable Q) (hu : U ≤ N) (he : selectionCost c k h (L+U+U) ≤ N)
    (hcf : c ≤ f) (ht : H ≤ R (x+1)) (hv : V ≤ M) (hm : V*V+V*V ≤ M)
    (hi : Fintype.card I ≤ V) (hz : z ≤ V*V)
    (hb : selectionCost c k h (L+R x) ≤ V) (hf : selectionCost f k 1 (L+R x) ≤ V)
    (jobs : ∀ i, Deferred L U c k h R (W i) x (x+1))
    (earlier : let B := selectionCost f k 1 (L+R x)
               NestedWindows d f (k-1) (z*B) B (R (x+1)) Q) :
    NestedWindows d f (k-1) (M*M) M H (Joint W L N Q) := by
  let B := selectionCost c k h (L+R x)
  have task (i) : NestedWindows d f (k-1) (B*B) M H
      (fun Y t => (W i).Full L Y t N Y N) := by
    apply (NestedWindows.relax (jobs i) full_stable hcf le_rfl (hb.trans hv) ht).map
    exact fun _ _ _ _ h => (h.relax le_rfl le_rfl le_rfl he).enlarge hu
  have alljobs := NestedWindows.all (fun i Y t => (W i).Full L Y t N Y N)
    (fun _ => full_stable) task
  have early := earlier.relax hs le_rfl le_rfl (hf.trans hv) ht
  apply (early.pair alljobs hs).relax (joint_stable hs) le_rfl _ le_rfl le_rfl
  have hjobs : Fintype.card I*(B*B) ≤ V*V*M := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hi hb) (hb.trans hv)
  apply (Nat.add_le_add (Nat.mul_le_mul hz (hf.trans hv)) hjobs).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ hm

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
