import Proofs.Upper.NestedCarry.Run

/-! The same threshold works for every pair. At the top there
are no inherited tests. In the interior the returned parameters
and the obligation pass unchanged to the calling tree. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k f u₀ : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d} {D : ℕ → ℕ → Prop}

theorem carry_next (a : ℕ) :
    ∃ c, ∀ {r k t f b : ℕ}, c ≤ t → 2 ≤ k →
      NestedPaced false r k a f b → NestedCarry r k t f b →
      NestedCarry (r+2) (k+1) t f b := by
  obtain ⟨c,hc⟩ := nested_run a 0 0
  refine ⟨c+2,?_⟩
  intro r k t f b ht hk scan lower d L α F v D hv hs U hD
  let P := fun Z => ∃ i ∈ v.items, F i = Z
  obtain ⟨u,hu,sz⟩ := internal_label (P := P) hv.ready (fun i hi => ⟨i,hi,rfl⟩)
  have hU : cutoff (k+1) c (max L t) ≤ U :=
    (cutoff_two (by omega : 3 ≤ k+1) (ht.trans (le_max_right ..))).trans (le_max_right ..)
  obtain ⟨K,hK,M,Y,hl,hm,hy,done',ans⟩ :=
    hc hk scan lower (by simp) hv.pos hv.dim hv.first hv.last le_rfl rfl
      (Carry.fits hv.pos le_rfl) hu (sz.le.trans hv.size) hU hs hD
  refine ⟨K,hK.trans hU,M,Y,hl,hm,hy,done',fun old => ans ?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact old i hi

theorem nested_top (a : ℕ) :
    ∃ c, ∀ {r k t f b : ℕ}, 2 ≤ k →
      NestedPaced true r k a f b → NestedCarry r k t f b →
      ∀ {d L : ℕ} {s : Chain d}, d = r+2 → s.Problem L →
        s.Closed (cutoff (k+1) c (max L t)) := by
  obtain ⟨u,g,hg⟩ := top_label
  obtain ⟨c,hc⟩ := nested_run a u g
  refine ⟨c,?_⟩
  intro r k t f b hk scan lower d L s hd hs
  obtain ⟨e,eq,hl,fit,u,hu,sz⟩ := hg hd hs
  have same : Stable (fun _ _ => True) := fun _ _ _ => trivial
  obtain ⟨K,hK,_,_,_,_,_,_,ans⟩ :=
    hc hk scan lower (fun _ => hd) hs.positive hs.dim hs.first hs.last hl eq fit hu sz
      le_rfl same (NestedWindows.fixed same trivial)
  exact Chain.Exec.weaken (ans (fun _ h => h.elim)) hK

theorem joint_descent : JointDescent := by
  intro a l f b hc base
  obtain ⟨u,hu⟩ := carry_next l
  obtain ⟨v,hv⟩ := carry_next a
  obtain ⟨c,ht⟩ := nested_top a
  refine ⟨u+v,c,?_⟩
  intro k hk scans top
  refine ht (by omega : 2 ≤ k) top ?_
  clear top
  induction k,hk using Nat.le_induction with
  | base =>
    exact hu (Nat.le_add_right ..) le_rfl base (carry_start hc)
  | succ i hi ih =>
    rw [Nat.mul_succ]
    exact hv (Nat.le_add_left ..) (by omega : 2 ≤ i) (scans i hi (Nat.lt_succ_self _))
      (ih (fun j hj h => scans j hj (h.trans (Nat.lt_succ_self _))))

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
