import Statements.PriceThreshold
import Proofs.Upper.SublinearLoss.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}

@[simp] theorem Track.mem_low : i ∈ X.low P T t ↔ i ∈ P ∧ (X t).price i ≤ T := mem_filter

theorem Track.low_sub (X : Track d I J K O) (P : Finset O) (T : ℝ) (t : ℕ) :
    X.low P T t ⊆ P := filter_subset ..

theorem Follows.earlier_low (hx : Follows X G s U) (hp : P ⊆ G.roots s U)
    (ht : t ∈ s.times) (ha : a ∈ s.times) (he : a ≤ t) : X.low P T t ⊆ X.low P T a := by
  intro i hi
  obtain ⟨hi,h⟩ := Track.mem_low.mp hi
  exact Track.mem_low.mpr ⟨hi,(hx.root_le (hp hi) ha ht he).trans h⟩

theorem Follows.above (hx : Follows X G s U) (hp : P ⊆ G.roots s U) (ha : X.above s P T)
    (ht : t ∈ s.times) (hi : i ∈ P) : T ≤ (X t).price i :=
  (ha i hi).trans (hx.root_le (hp hi) (mem_good ht).lo_mem ht (mem_times.mp ht).1)

variable [DecidableEq O]

theorem Follows.activation (hx : Follows X G s U) (hp : P ⊆ G.roots s U)
    (hs : s.good) (ha : X.above s P (-T)) :
    Activation X G s U (U \ X.low P T s.last) (X.low P T) T T := by
  refine ⟨sdiff_subset,?_,?_,?_,?_⟩
  · intro t ht i hi
    have h : i ∈ X.low P T s.last := by simp at hi; exact Track.mem_low.mpr hi.2
    exact hx.earlier_low hp hs.last_mem ht (le_last ht) h
  · intro t ht i hi
    obtain ⟨hi,h⟩ := Track.mem_low.mp hi
    exact abs_le.mpr ⟨hx.above hp ha ht hi,h⟩
  · intro i _ t ht _
    exact fun h => hx.earlier_low hp (link_right ht) (link_left ht) (Nat.le_succ _) h
  intro i _ t _ _ h h'
  obtain ⟨hi,hq⟩ := Track.mem_low.mp h
  have he : T < (X (t+1)).price i := lt_of_not_ge fun he => h' (Track.mem_low.mpr ⟨hi,he⟩)
  exact ⟨hq.trans_lt he,he.le⟩

theorem Track.price_part (X : Track d I J K O) (P : Finset O) (T : ℝ) (t : ℕ)
    (v : O → ℝ) : pairing P (X.deduction (X.low P T) t) v =
      pairing (X.low P T t) (X t).price v := by
  unfold pairing
  rw [← sum_subset (X.low_sub P T t)
    (f:=fun i => X.deduction (X.low P T) t i * v i)
    (fun i _ hi => by simp [deduction,hi])]
  exact sum_congr rfl fun i hi => by simp only [deduction,if_pos hi]

theorem low_roots (hp : P ⊆ G.roots s U) (V : Finset O) :
    P \ V ⊆ G.roots s (U \ V) := by
  intro i hi
  obtain ⟨hi,he⟩ := mem_sdiff.mp hi
  obtain ⟨hu,hw⟩ := Layout.mem_roots.mp (hp hi)
  exact Layout.mem_roots.mpr ⟨mem_sdiff.mpr ⟨hu,he⟩,hw⟩

theorem low_rest (hv : V ⊆ P) : (U \ V) \ (P \ V) = U \ P := by
  ext i
  simp only [mem_sdiff]
  exact ⟨fun ⟨⟨hu,he⟩,hn⟩ => ⟨hu,fun hi => hn ⟨hi,he⟩⟩,
    fun ⟨hu,hn⟩ => ⟨⟨hu,fun hi => hn (hv hi)⟩,fun hi => hn hi.1⟩⟩

end VASS.Ordinary.Travel.Pricing
