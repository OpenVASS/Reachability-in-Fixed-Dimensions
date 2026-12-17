import Proofs.Upper.GreedyPieces.Maximal

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}

namespace Partition

theorem sum_edges (ho : Partition s ok Λ n) {w : ℕ → ℝ} (hf : ∀ t ∈ s.links, 0 ≤ w t) :
    (∑ j ∈ range (n-1), ∑ t ∈ (Λ.more j).links, w t) ≤ ∑ t ∈ s.links, w t := by
  have hs : (Λ.band 0 (n-1)).times ⊆ s.links := by
    intro t ht
    obtain ⟨hl,hu⟩ := Cuts.mem_band.mp ht
    have hn : 0 < n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hu
      exact hu.not_ge hl
    have hh : Λ.time (n-1) < s.hi := (Λ.sorted (by omega : n-1 < n)).trans_eq ho.hi
    rw [ho.lo] at hl
    exact mem_links.mpr ⟨hl,by omega⟩
  have he (j) : (Λ.more j).links = (Λ.piece j).times := rfl
  simp only [he]
  exact (Λ.range_sum (n-1) w).le.trans
    (sum_le_sum_of_subset_of_nonneg hs (fun t ht _ => hf t ht))

theorem fee (ho : Partition s ok Λ n) (hs : s.good)
    {q₀ : ℕ → Prop} {w : ℕ → ℝ}
    (hf : ∀ t ∈ s.times, 0 ≤ w t) (he : s.steady q₀ w)
    (hc : ∀ j, j+1 < n → ¬ (Λ.more j).whole q₀) :
    (∑ j ∈ range n, (Λ.piece j).fee q₀ w) ≤ 3*s.fee q₀ w := by
  have ht : (∑ j ∈ range (n-1), (Λ.piece j).fee q₀ w) ≤ 2*s.fee q₀ w := by
    refine le_trans (b:=∑ j ∈ range (n-1), (Λ.more j).boundaries q₀ w) ?_ ?_
    · apply sum_le_sum
      intro j hj
      have hj' : j+1 < n := by have := mem_range.mp hj; omega
      have h₁ (t) (ht : t ∈ (Λ.more j).times) := hf t ((ho.more hj').times ht)
      have h₂ := he.sub (ho.more hj')
      exact (fee_inside (Λ.piece_more j) h₁ h₂).trans
        ((Λ.more_good j).fee_le h₁ h₂ (hc j hj'))
    exact (ho.sum_edges (w:=fun t => if q₀ t then w t + w (t+1) else 0)
      (fun _ ht => boundary_nonneg hf _ ht)).trans (hs.boundaries_le hf he)
  have hn := ho.pos hs
  have hl := fee_inside (ho.piece (by omega : n-1 < n)) hf he
  rw [← Nat.sub_add_cancel hn,sum_range_succ]
  linarith only [ht,hl]

end Partition

variable [DecidableEq O]

theorem Allowed.sub (he : Allowed X G U P C φ s) (hr : r.inside s) :
    Allowed X G U P C φ r :=
  he.imp (fun h => h.sub hr) (fun h => h.mono (Layout.roots_inside hr))

theorem Greedy.child (h : Greedy X G s U P C φ Λ n) (hj : j+1 < n) (hi : i ∈ U \ P) :
    ¬(Λ.more j).whole (G.cut i) :=
  fun hw => h.maximal j hj (Or.inr ⟨i,Layout.mem_roots.mpr ⟨hi,hw⟩⟩)

theorem Greedy.bill [Fintype I] [Fintype O] [Fintype K] (h : Greedy X G s U P C φ Λ n)
    (hx : Runs X G s U A b) (E : ℕ) :
    (∑ j ∈ range n, X.bill G (Λ.piece j) (U \ P) E) ≤
      3*X.bill G s (U \ P) E := by
  simp only [Track.bill,Track.load,sum_add_distrib,h.sum,Layout.sum]
  rw [sum_comm (s:=range n),mul_add,mul_sum]
  refine add_le_add (by change X.load s E ≤ 3*X.load s E; linarith only [hx.load_nonneg E]) ?_
  apply sum_le_sum
  intro i hi
  have hu := (mem_sdiff.mp hi).1
  exact h.fee hx.good (hx.regular.nonneg i hu) (hx.regular.steady i hu)
    (fun _ hj => h.child hj hi)

end VASS.Ordinary.Travel.Pricing
