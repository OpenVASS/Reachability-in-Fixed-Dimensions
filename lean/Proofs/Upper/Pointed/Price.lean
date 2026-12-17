import Proofs.Upper.Pointed.Corner
import Proofs.Upper.LineBound.Local
import Proofs.Upper.Box.Capacity

namespace VASS.Ordinary.Raw.Plane

open Linear.Ordered Linear.Grouping

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

def pathPrice (L D : ℕ) := L*(L*D)

def travelCost (L D : ℕ) :=
  let P := pathPrice L (L*L)
  L * (pathPrice L D + P + P) + L*L

theorem short_cost (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hf : ∀ i, (f i).natAbs ≤ L) (hr : ReachControl G q p) :
    ∃ u, Walk G q u p ∧ (cost f u).natAbs ≤ pathPrice L (L*L) ∧
      ∀ i, (effect u i).natAbs ≤ L*L := by
  obtain ⟨u,hu,he⟩ := hr.simple
  have hh (i) := (effect_bound hu.subset i L (fun _ h => hv _ h i)).trans
    (Nat.mul_le_mul_right _ (he.trans hl))
  exact ⟨u,hu,(pairing_bound hf hh).trans (Nat.mul_le_mul_right _ hd),hh⟩

theorem Pointed.variation (h : Pointed G L) (hd : d ≤ L) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) (hw : Walk G p w q) (hr : ReachControl G q p)
    (he : ∀ i, (effect w i).natAbs ≤ D) : Reward.Variation w (travelCost L D) := by
  obtain ⟨f,hf,hc⟩ := h
  have h₀ : (cost f w).natAbs ≤ pathPrice L D :=
    (pairing_bound hf he).trans (Nat.mul_le_mul_right _ hd)
  rintro u v rfl i
  obtain ⟨r,hu,hv'⟩ := hw.cut
  obtain ⟨a,ha,ha',ha''⟩ := short_cost hd hl hv hf (ReachControl.trans ⟨_,hv'⟩ hr)
  obtain ⟨b,hb,hb',_⟩ := short_cost hd hl hv hf (hr.trans ⟨_,hu⟩)
  have h₁ := (hc _ _ (hv'.append hb)).1
  let P := pathPrice L (L*L)
  have h₂ : cost f (u++a) ≤ ((pathPrice L D + P + P : ℕ) : ℤ) := by
    rw [cost_append] at h₀ h₁ ⊢
    unfold P
    omega
  have ht := (hc _ _ (hu.append ha)).2 i
  have h₃ := ht.trans (mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg L))
  rw [← Int.natCast_mul,effect_append] at h₃
  have := ha'' i
  change (effect u i).natAbs ≤ L * (pathPrice L D+P+P) + L*L
  omega

def cornerCost (L T : ℕ) := travelCost L (corner L T)

theorem corners (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : cycleRank G ≤ 2) (h : Pointed G L)
    (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hi : Live G i) (hp : ¬Parallel G i j)
    (h₁ : x.stock i ≤ T) (h₂ : x.stock j ≤ T) (h₃ : y.stock i ≤ T) (h₄ : y.stock j ≤ T)
    (hN : 0 < N) (hn : d ≤ N) (hm : cornerCost L T ≤ 2^N) :
    Compact G x y N R := by
  have ht := h.variation hd hl hv hw.walk hr
    (corner_bound hl hv hg hw hr hi hp h₁ h₂ h₃ h₄)
  apply Reward.Range.fixed_model ⟨G,w,x,y⟩ N R hN hn hw
  intro u v h' l
  exact (ht u v h' l).trans (hm.trans (Chain.Gap.exp_mono (Nat.le_add_left ..)))

end VASS.Ordinary.Raw.Plane
