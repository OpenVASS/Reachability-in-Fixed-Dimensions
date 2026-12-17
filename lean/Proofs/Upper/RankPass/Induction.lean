import Proofs.Upper.RankPass.Pass

/-! Finitely many internal passes suffice for any fixed top call.
The threshold depends only on the uniform scan constant. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem iterate_pairs (a : ℕ) :
    ∃ t, ∀ (f : ℕ → ℕ) (m : ℕ), 3 ≤ m → 3 ≤ f 3 →
      (∀ i, 3 ≤ i → i < m → f i + 1 ≤ f (i+1)) →
      (∀ i, 3 ≤ i → i < m → Paced false (2*i) (f i) a) →
      3 ≤ f m ∧ Lower (2*m) (f m) t := by
  obtain ⟨c,hc⟩ := lower_six
  obtain ⟨v,hv⟩ := lower_step a
  refine ⟨c+v,?_⟩
  intro f m hm base
  induction m,hm using Nat.le_induction with
  | base =>
    intro _ _
    refine ⟨base,Lower.increase ?_ base⟩
    exact hc (c+v) (Nat.le_add_right ..)
  | succ i hi ih =>
    intro growth scans
    obtain ⟨hf,lower⟩ := ih
      (fun l hl e => growth l hl (e.trans (Nat.lt_succ_self _)))
      (fun l hl e => scans l hl (e.trans (Nat.lt_succ_self _)))
    have h := growth i hi (Nat.lt_succ_self _)
    have next : Lower (2*i+2) (f i+1) (c+v) := by
      exact hv _ _ (c+v) (Nat.le_add_left ..) (by omega : 2 ≤ f i)
        (scans i hi (Nat.lt_succ_self _)) lower
    rw [Nat.mul_succ]
    exact ⟨by omega,Lower.increase next h⟩

theorem close_top (a : ℕ) : ∃ t c, ∀ (f : ℕ → ℕ) (m : ℕ),
    3 ≤ m → 3 ≤ f 3 →
    (∀ i, 3 ≤ i → i < m → f i + 1 ≤ f (i+1)) →
    (∀ i, 3 ≤ i → i < m → Paced false (2*i) (f i) a) →
    Paced true (2*m) (f m) a →
    ∀ {d L : ℕ} {s : Chain d}, d = 2*m+2 → s.Problem L →
      s.Closed (cutoff (f m+1) c (max L t)) := by
  obtain ⟨t,ht⟩ := iterate_pairs a
  obtain ⟨c,hc⟩ := top_pass a
  refine ⟨t,c,?_⟩
  intro f m hm base growth scans final
  obtain ⟨hf,lower⟩ := ht f m hm base growth scans
  exact hc _ _ _ (by omega : 2 ≤ f m) final lower

theorem close_internal (a : ℕ) : ∃ t c, ∀ (f : ℕ → ℕ) (m : ℕ),
    3 ≤ m → 3 ≤ f 3 →
    (∀ i, 3 ≤ i → i < m → f i + 1 ≤ f (i+1)) →
    (∀ i, 3 ≤ i → i ≤ m → Paced false (2*i) (f i) a) →
    Carry (2*m+2) (fun L => cutoff (f m+1) c (max L t)) := by
  obtain ⟨t,ht⟩ := iterate_pairs a
  obtain ⟨c,hc⟩ := internal_pass a
  refine ⟨t,c,?_⟩
  intro f m hm base growth scans
  obtain ⟨hf,lower⟩ := ht f m hm base growth (fun i hi h => scans i hi h.le)
  exact hc _ _ _ (by omega : 2 ≤ f m) (scans m hm le_rfl) lower

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
