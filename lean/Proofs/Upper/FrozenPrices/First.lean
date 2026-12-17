import Statements.FrozenPrices
import Proofs.Upper.TrackRows.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

theorem Follows.first [DecidableEq O] (hx : Follows X G s U)
    (hv : V ⊆ U) (hc : G.calm s U X.rate δ)
    (ho : G.fixed s (U \ V) (fun t => (X t).price)) (hd : 0 ≤ δ) :
    ∃ z : ℕ → O → ℝ, (∀ t ∈ s.times, ∀ i ∉ V, z t i = 0) ∧
      (∀ t ∈ s.times, ∀ i, |z t i| ≤ δ) ∧ G.moves s U X z ∧ G.starts s U z ∧
      (∀ t ∈ s.times, ∀ i ∈ U, z t i ≤ 0) ∧
      G.fixed s U (fun t i => (X t).price i + z t i) := by
  have hex (i) (t) (ht : t ∈ s.times) := exists_block (G.cut i) ht
  letI : Inhabited Span := ⟨s⟩
  choose! r hr ht using hex
  let z t i := if i ∈ V then (X (r i t).lo).price i - (X t).price i else 0
  have he (i) (hi : i ∈ V) (t) : z t i = X.rate i (r i t).lo - X.rate i t :=
    if_pos hi
  have hz (t) (i) (hi : i ∉ V) : z t i = 0 := if_neg hi
  have hm (i t) (hu : t ∈ s.times) :
      label (G.cut i) (r i t).lo = label (G.cut i) t :=
    (hr _ _ hu).2.2.1.eq (hr _ _ hu).1.lo_mem (ht i t hu)
  have hu (t) (hi : t ∈ s.links) (i) (hj : ¬ G.cut i t) : r i t = r i (t+1) := by
    have h₁ := hr i t (link_left hi)
    have h₂ := hr i _ (link_right hi)
    exact h₂.unique h₁ (ht i _ (link_right hi))
      ((h₁.fiber (ht _ _ (link_left hi)) (link_right hi)).mpr (label_edge.mpr hj).symm)
  refine ⟨z,fun t _ => hz t,?_,?_,?_,?_,?_⟩
  · intro t hu i
    by_cases hi : i ∈ V
    · rw [he _ hi]
      exact (hc i (hv hi)).abs ((hr i t hu).2.1.times (hr _ _ hu).1.lo_mem) hu (hm i t hu)
    · rw [hz _ _ hi,abs_zero]; exact hd
  · intro i _ t hl hq hp
    simp only [z,hu t hl i hq,hp]
  · intro i _ u h
    have ht' := (mem_parts.mp h).2.1.times (mem_parts.mp h).1.lo_mem
    have eq := (mem_parts.mp h).unique (hr i _ ht') (mem_parts.mp h).1.lo_mem (ht i _ ht')
    simp [z,eq]
  · intro t hu i hi
    by_cases hv' : i ∈ V
    · rw [he _ hv']
      exact sub_nonpos.mpr ((hx.rising _ hi).le ((hr i t hu).2.1.times (hr _ _ hu).1.lo_mem)
        hu (hm i t hu) (mem_times.mp (ht i t hu)).1)
    · exact (hz _ _ hv').le
  · intro i hi t hl hq
    by_cases hi' : i ∈ V
    · simp [z,hi',hu t hl i hq]
    · simp only [hz _ _ hi',add_zero]
      exact ho i (mem_sdiff.mpr ⟨hi,hi'⟩) t hl hq

end VASS.Ordinary.Travel.Pricing
