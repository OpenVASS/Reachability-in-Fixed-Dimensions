import Proofs.Upper.SelectedSide.Side

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L U B M N E X s h D S T p q : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W V F : Finset (Fin d)} {A : Chunk d} {a : Arc d} {H : Space d}
  {t us vs : List (Site d)} {Y : Site d} {cs : List (Chunk d)}
  {Z : MovementPlan d} {m n : List (MovementPlan d)} {α : Stock d}

theorem mixed_selection :
    ∃ a b, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (L s h U : ℕ), d ≤ L → G.length ≤ L → BoundUpdates G L →
      CoversClosed G H → A.Good G s h U →
      (Compressible (silentSpace H A.waiting) (J \ A.waiting) ∨ rankOn H A.waiting ≤ 2) →
      ∃ t, Selected G (J \ A.waiting) A (elementary a (L+s)) (elementary b (L+s+U)) t := by
  obtain ⟨b₁,h₁⟩ := timed_sites
  obtain ⟨a₂,b₂,h₂⟩ := projected_part
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := ((e.elementary a₂).add ((Bounds.Within.const 4).mul e)).add (.const 2)
  obtain ⟨b,hb⟩ := (e.elementary b₁).add (e.elementary b₂)
  refine ⟨a,b,?_⟩
  intro d G H J A L s h U hd hl hv hg hc hp
  have hm : elementary a₂ (L+s)+4*(L+s)+2 ≤ elementary a (L+s) := ha _
  have hn : elementary b₁ (L+s+U)+elementary b₂ (L+s+U) ≤ elementary b (L+s+U) := hb _
  rcases hp with hp|hp
  · obtain ⟨t,ht⟩ := h₁ G H A _ _ _ _ _ hd hl hv hg hc hp
    have h₀ : Selected G (J \ A.waiting) A (max L (4*d+2)) (elementary b₁ (L+U)) t :=
      ⟨(ht.dated.staged hc).increase (le_max_left ..),ht.count.trans (le_max_right ..),
        ht.paid,ht.finish⟩
    have hN := (elementary_mono b₁ (by omega : L+U ≤ L+s+U)).trans
      ((Nat.le_add_right ..).trans hn)
    exact ⟨t,h₀.weaken (Finset.Subset.refl _) (by omega) hN⟩
  obtain ⟨t,ht⟩ := h₂ G A _ _ _ _ hd hl hv hc ((rankOn_le hg.space _).trans hp)
  exact ⟨t,ht.weaken (Finset.subset_univ _) (by omega) (by omega)⟩

theorem mixed_side : MixedSide := by
  obtain ⟨a,b,hb⟩ := mixed_selection
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := e.mul (e.add (e.elementary b))
  refine ⟨a,c,?_⟩
  intro d G H J W x y w cs L s h U hd hl hv hg hs hm M
  obtain ⟨m,ht⟩ := selected_side _ J _ _ _ _ _ _ _ _ _ _ hs
    (fun A hA => hb G H J A L _ _ _ hd hl hv hg (hs.parts _ hA).1 (hm A hA))
  refine ⟨m,ht.enlarge ?_⟩
  exact (Nat.mul_le_mul (by omega : d ≤ L+s+U)
    (Nat.add_le_add (by omega : U ≤ L+s+U) le_rfl)).trans (hc (L+s+U))

end VASS.Ordinary.Raw.Terminal
