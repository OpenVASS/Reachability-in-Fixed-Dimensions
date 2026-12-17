import Proofs.Upper.ExactStores.Map

/-! At maximal rank every surviving component sees all active rows of
the old kernel. A second independent store therefore lowers its rank,
while smaller components already satisfy the sharper estimate. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {M' L' T : ℕ} {Q : List (Arc d)} {E : Finset (Fin d)}
    {x' y' x'' y'' : Config d} {g : ℕ → ℕ} {i : Fin d}

theorem ExactMap.image (h : ExactMap G K f D) (hg : cycleSpace G ≤ H) (hd : D ⊆ W)
    (ht : rankOn H W ≤ rankOn (cycleSpace K) W + rankOn H D) :
    (cycleSpace K).map (mask W) = (silentSpace H D).map (mask W) := by
  refine equal_space (Submodule.map_mono (h.space hg)) ?_
  change rankOn (silentSpace H D) W ≤ rankOn (cycleSpace K) W
  have := rankOn_silent H hd
  omega

theorem ExactMap.live (h : ExactMap G K f D) (hg : cycleSpace G ≤ H)
    (hd : D ⊆ W) (hi : i ∈ W) (ha : ∃ v ∈ silentSpace H D, v i ≠ 0)
    (ht : rankOn H W ≤ rankOn (cycleSpace K) W + rankOn H D) :
    ∃ v ∈ cycleSpace K, v i ≠ 0 := by
  obtain ⟨v,hv,he⟩ := ha
  have h' : mask W v ∈ (cycleSpace K).map (mask W) := by
    rw [h.image hg hd ht]
    exact ⟨v,hv,rfl⟩
  obtain ⟨u,hu,he'⟩ := h'
  have h₀ : u i = v i := by simpa [mask_apply,hi] using congrFun he' i
  exact ⟨u,hu,by rwa [h₀]⟩

theorem kernel_rank (hi : i ∈ E) (ha : ∃ v ∈ silentSpace H D, v i ≠ 0) :
    1 ≤ rankOn (silentSpace H D) E :=
  (Outer.active_responsive _).rank (Outer.mem_active.mpr ha) hi

theorem ExactMap.two_losses (h : ExactMap G K f D) (h' : ExactMap K Q g E)
    (hg : cycleSpace G ≤ H) (hd : D ⊆ W) (he : E ⊆ W)
    (hi : i ∈ E) (ha : ∃ v ∈ silentSpace H D, v i ≠ 0) :
    rankOn (cycleSpace Q) W + rankOn H D + 1 ≤ rankOn H W := by
  have := h'.rank (h.space hg) he
  have := kernel_rank hi ha
  have := rankOn_silent H hd
  omega

theorem ExactMap.next (h : ExactMap G K f D) (hg : cycleSpace G ≤ H)
    (hd : D ⊆ W) (he : E ⊆ W) (hi : i ∈ E) (ha : ∃ v ∈ silentSpace H D, v i ≠ 0)
    (hp : rankOn H W ≤ r + rankOn H D + 1) : LocalProjection K W E r := by
  intro Z hZ
  have hm := h.restrict hZ.sub
  have hs := hm.rank hg hd
  by_cases ht : rankOn H W ≤ rankOn (cycleSpace Z.graph) W + rankOn H D
  · have := hm.live hg hd (he hi) ha ht
    have := (Outer.active_responsive _).rank (Outer.mem_active.mpr this) hi
    omega
  omega

end VASS.Ordinary.Raw.Terminal
