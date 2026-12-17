import Proofs.Upper.PlanarScan.Side

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

namespace Scales

def cap (a L : ℕ) (R : ℕ → ℕ) (x : ℕ) := elementary a (L+R x)

theorem cap_mono (a L : ℕ) (hr : Monotone R) : Monotone (cap a L R) :=
  fun _ _ h => elementary_mono a (Nat.add_le_add_left (hr h) _)

theorem planar :
    ∃ a b, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (L U : ℕ) (R : ℕ → ℕ) (p q : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L → CoversClosed G H →
      A.Good G (R p) (R q) U →
      ((Compressible (silentSpace H A.waiting) (J \ A.waiting) ∨ rankOn H A.waiting ≤ 2) ∨
        dimension (silentSpace H A.waiting) ≤ 2) → Monotone R →
      Request d p q (StockPath.contactCost d)
        (fun x y => Part G J A (elementary b (L+R p+U)) (cap a L R x) (R y)) := by
  obtain ⟨a₁,b₁,h₁⟩ := mixed_selection
  obtain ⟨a₂,b₂,h₂⟩ := planar_part
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := (e.elementary a₁).add (e.elementary a₂)
  obtain ⟨b,hb⟩ := (e.elementary b₁).add (e.elementary b₂)
  refine ⟨a,b,?_⟩
  intro d G H J A L U R p q hd hl hv hg ht hp hr
  have hm (x) : elementary a₁ (L+R x) + elementary a₂ (L+R x) ≤ cap a L R x := ha _
  have hn : elementary b₁ (L+R p+U) + elementary b₂ (L+R p+U) ≤
      elementary b (L+R p+U) := hb _
  rcases hp with hp | hp
  · obtain ⟨t,h⟩ := h₁ G H J A _ _ _ _ hd hl hv hg ht hp
    have h' : Part G J A (elementary b₁ (L+R p+U)) (elementary a₁ (L+R p)) (R q) :=
      ⟨t,licensed_stops _ _ _ _ _ _ _ ht (.inl h.access),h.count,h.paid,h.finish⟩
    exact fixed (h'.relax ((Nat.le_add_right ..).trans hn)
      ((Nat.le_add_right ..).trans (hm p)) le_rfl)
      (shrinks _ _ _ _ (cap_mono _ _ hr) hr)
  intro l r z _ hq hw
  obtain ⟨x,y,hxy,t,h⟩ := h₂ G H A (J \ A.waiting) _ _ _ _ R l r z hd hl hv hg ht hp hr hw
  have h' : Part G J A (elementary b₂ (L+U)) (elementary a₂ (L+R x)) (R y) :=
    ⟨t,licensed_stops _ _ _ _ _ _ _ (ht.relax le_rfl (hr (hxy.2.1.trans hq)) le_rfl)
      (.inr h.dates),h.count,h.paid,h.finish⟩
  have hN := (elementary_mono b₂ (by omega : L+U ≤ L+R p+U)).trans
    ((Nat.le_add_left ..).trans hn)
  exact ⟨x,y,hxy,h'.relax hN ((Nat.le_add_left ..).trans (hm x)) le_rfl⟩

end Scales
end VASS.Ordinary.Raw.Terminal
