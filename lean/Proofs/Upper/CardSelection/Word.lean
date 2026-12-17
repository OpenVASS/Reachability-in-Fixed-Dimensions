import Proofs.Upper.CardSelection.Frame

/-! On any word, lift the positive rule through an enlargement
with the same waiting projection. The zero-rank case needs no
test of a cumulative peak. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}

theorem stationary_cost : ∃ u, ∀ d L t, d ≤ L → 4*d+2 ≤ price u (L+t) := by
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨u,hu⟩ := ((Bounds.Within.const 4).mul h).add (.const 2)
  exact ⟨u,fun d L t hd => (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hd) 2).trans
    ((hu L).trans (price.pad le_rfl (Nat.le_add_right ..)))⟩

theorem sliced (ho : OfferedList G A a b m) (hpo : Pooled G A a b P k) :
    a ≤ b ∧ ∃ cs : List (Visit d P), Visits G A a (b+1) cs ∧ PoolsAt G A cs ∧
      cs.length ≤ k ∧ moves cs = m := by
  have hab : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨cs,hcs,hn,ht⟩ := hpo
  obtain ⟨ds,hds,hd,he,hsub⟩ := ht.slice hcs le_rfl hab (Nat.lt_succ_self _) ho
  have h : ds.length ≤ cs.length := by simpa only [List.length_map] using hsub.length_le
  exact ⟨hab,ds,hds,hd,h.trans hn,he⟩

theorem word_frame (e : ℕ) :
    ∃ f g, ∀ {d r c L a b P n k : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    3 ≤ r → Ranked e c (r-1) → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → (∃ z ∈ V, Available T z) →
    rankOn H A.waiting + rankOn V T ≤ 2*r+1 →
    d ≤ n → P ≤ L → k ≤ L+1 → (P ≤ n ∨ k ≤ n) →
    Pooled G A a b P k → OfferedList G A a b m → x ∈ V → Ledger.Paid T x m → Monotone R →
    Choice G A T x a b m c (r-1) (fun B => price f (L+B)) R (elementary g n) 1 := by
  obtain ⟨v,_,hv⟩ := word e
  obtain ⟨u,hu⟩ := stationary_cost
  obtain ⟨g,hg⟩ := simple_letters
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨w,hw⟩ := ((h.elementary g).add (.const 1)).pair h
  refine ⟨v+u,w,?_⟩
  intro d r c L a b P n k G A H T x m R hr ih sc V hs hz hd hn hP hk halt hpo ho hx hp hR
  by_cases ht : rankOn V T = 0
  · intro p q z hl
    have h₀ := (hu d L (R p) sc.dim).trans
      (price.mono (Nat.le_add_left u v) le_rfl)
    refine ⟨p,q,⟨le_rfl,le_rfl,?_⟩,?_⟩
    · exact (Nat.add_le_add_left (Scan.width_mono d (Nat.le_add_left ..)) p).trans hl
    rw [one_mul]
    exact Plan.single ((stationary (h := R q) sc ht ho hp).relax
      ((Nat.le_add_right ..).trans (price.base ..)) le_rfl h₀) (by omega) ((by omega : 1 ≤ 4*d+2).trans h₀)
  obtain ⟨hab,cs,hcs,_,hc,rfl⟩ := sliced ho hpo
  have hh : Alphabet.testCost d 0 (Fintype.card (Letter d P)) ≤ elementary w n ∨
      cs.length ≤ elementary w n :=
    halt.imp (fun h => (hg d P n hn h).trans (hw n).1) (fun h => hc.trans (h.trans (hw n).2))
  exact (hv G A H T x cs R hr ih sc hP hs hz (Nat.pos_of_ne_zero ht) hd hab hcs (hc.trans hk)
    hx hp hR hh).relax le_rfl (fun _ => price.mono (Nat.le_add_right ..) le_rfl)
      (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_right ..) le_rfl))

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
