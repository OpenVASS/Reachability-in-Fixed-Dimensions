import Proofs.Upper.TrackReversal.Time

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
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

theorem Span.reversed_label (ha : a ∈ s.times) (ht : t ∈ s.times)
    (he : label g₀ (s.back a) = label g₀ (s.back t)) :
    label (fun j => g₀ (s.edge j)) a = label (fun j => g₀ (s.edge j)) t := by
  have h (a t : ℕ) (ha : a ∈ s.times) (ht : t ∈ s.times) (hle : a ≤ t)
      (he : label g₀ (s.back a) = label g₀ (s.back t)) :
      label (fun j => g₀ (s.edge j)) a = label (fun j => g₀ (s.edge j)) t := by
    refine label_eq_of (fun j hj hj' => ?_) hle
    have hu : j ∈ s.links := mem_links.mpr
      ⟨(mem_times.mp ha).1.trans hj,lt_of_le_of_lt hj' (mem_times.mp ht).2⟩
    have hl : s.back t ≤ s.edge j ∧ s.edge j < s.back a := by
      rw [edge_eq hu,back_eq ha,back_eq ht]
      have := le_last ht
      omega
    exact of_label_eq he.symm hl.1 hl.2
  rcases le_total a t with hl|hl
  · exact h _ _ ha ht hl he
  exact (h _ _ ht ha hl he.symm).symm

theorem Span.label_back (ha : a ∈ s.times) (ht : t ∈ s.times) :
    label (fun i => g₀ (s.edge i)) a = label (fun i => g₀ (s.edge i)) t ↔
      label g₀ (s.back a) = label g₀ (s.back t) := by
  refine ⟨fun h => ?_,reversed_label ha ht⟩
  have he : label (fun i => g₀ (s.edge i)) (s.back (s.back a)) =
      label (fun i => g₀ (s.edge i)) (s.back (s.back t)) := by simpa
  simpa only [edge_edge] using reversed_label (Span.back_mem ha) (Span.back_mem ht) he

namespace Layout

@[simp] theorem reverse_reverse (G : Layout O) (s : Span) : (G.reverse s).reverse s = G := by
  simp [reverse]

theorem reverse_cell (ha : a ∈ s.times) (ht : t ∈ s.times) :
    a ∈ (G.reverse s).cell s t i ↔ s.back a ∈ G.cell s (s.back t) i := by
  rw [mem_cell,mem_cell,and_iff_right ha,and_iff_right (Span.back_mem ha)]
  exact label_back ht ha

theorem reverse_sub (ht : t ∈ s.times) (he : G.cell s (s.back t) i ⊆ G.cell s (s.back t) k) :
    (G.reverse s).cell s t i ⊆ (G.reverse s).cell s t k := by
  intro a ha
  have h := reverse_cell (G:=G) (i:=i) (mem_cell.mp ha).1 ht
  exact (reverse_cell (mem_cell.mp ha).1 ht).mpr (he (h.mp ha))

theorem Nested.reverse (hn : G.Nested s U) : (G.reverse s).Nested s U := by
  intro t ht i hi k hk
  exact (hn _ (Span.back_mem ht) _ hi _ hk).imp (reverse_sub ht) (reverse_sub ht)

theorem Regular.reverse (hg : G.Regular s U) : (G.reverse s).Regular s U := by
  refine ⟨?_,fun i hi t ht => hg.nonneg i hi _ (Span.back_mem ht)⟩
  intro i hi t ht he
  change G.peak i (s.back t) = G.peak i (s.back (t+1))
  rw [back_left ht,back_right ht]
  exact (hg.steady i hi _ (edge_mem ht) he).symm

theorem Regular.reverse_sum (hg : G.Regular s U) (hs : s.good) :
    (G.reverse s).sum s U = G.sum s U :=
  sum_congr rfl fun i hi => fee_back hs (hg.steady i hi)

theorem reverse_roots (hp : P ⊆ G.roots s U) : P ⊆ (G.reverse s).roots s U := by
  intro i hi
  obtain ⟨h,h'⟩ := mem_roots.mp (hp hi)
  exact mem_roots.mpr ⟨h,fun _ ht => h' _ (edge_mem ht)⟩

theorem Refines.reverse (he : H.Refines G s U) :
    (H.reverse s).Refines (G.reverse s) s U := fun _ hi _ ht => he _ hi _ (edge_mem ht)

theorem calm.reverse (hc : G.calm s U X.rate δ) :
    (G.reverse s).calm s U (X.reverse s).rate δ := by
  intro i hi a ha t ht he
  change -(X (s.back a)).price i - -(X (s.back t)).price i ≤ δ
  rw [neg_sub_neg]
  exact hc i hi _ (Span.back_mem ht) _ (Span.back_mem ha) ((label_back ha ht).mp he).symm

end Layout

end VASS.Ordinary.Travel.Pricing
