import Proofs.Upper.PlanarScan.Planar
import Proofs.Upper.ScannedInput.Lines

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

namespace Scales

def Each (G : List (Arc d)) (J : Finset (Fin d)) (cs : List (Chunk d))
    (E : ℕ) (C R : ℕ → ℕ) (p q K : ℕ) :=
  ∀ A ∈ cs, Request d p q K (fun x y => Part G J A E (C x) (R y))

theorem pair {F : Journey d} {A : Middle d} (hs : A.Cut F W V (R p) (R q) U)
    (hc : Monotone C) (hr : Monotone R)
    (hl : Each F.graph J A.left E C R p q K)
    (ht : Each (back F.graph) J A.right E C R p q K)
    (hw : p + Scan.width d ((d+d)*K + z) ≤ q) :
    ∃ i j, WindowLeft d p q z i j ∧
      (∃ m, LicensedSide F.graph J F.start A.first A.left
        (C i) (C i) (d*(U+E)) (R j) m) ∧
      (∃ n, LicensedSide (back F.graph) J F.finish A.last A.right
        (C i) (C i) (d*(U+E)) (R j) n) := by
  rw [Nat.add_mul] at hw
  have h₁ := request hs.left hc hr hl
  have h₂ := request hs.right hc hr ht
  obtain ⟨i,j,hij,hu,hv⟩ := h₁.pair h₂ (reduce _ _ _ _ hc hr) p q z le_rfl le_rfl hw
  exact ⟨i,j,hij,side hs.left hu,side hs.right hv⟩

theorem scan :
    ∃ a, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
      (J W V : Finset (Fin d)) (H : Space d) (L P U E : ℕ) (C R : ℕ → ℕ) (p q K z : ℕ),
      d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
      W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
      T.Realizes F.graph A.first A.middle A.last H P →
      Monotone C → Monotone R → Each F.graph J A.left E C R p q K →
      Each (back F.graph) J A.right E C R p q K →
      p + Scan.width d ((d+d)*K + z) ≤ q →
      ∃ i j, WindowLeft d p q z i j ∧
        ∀ M N, elementary a (L+R i+C i) ≤ M → L+d*(U+E) ≤ N →
          HasScan F H J W V T P M (R j) N := by
  obtain ⟨a,ha⟩ := licensed_rule
  refine ⟨a,?_⟩
  intro d l F A T J W V H L P U E C R p q K z hd hp hl hf hg hj hw hv hs ht hc hr h₁ h₂ hn
  obtain ⟨i,j,hij,h₃,h₄⟩ := pair hs hc hr h₁ h₂ hn
  have h' := hs.relax (hr hij.1) (hr hij.2.1) le_rfl
  refine ⟨i,j,hij,fun M N hm hn' => ?_⟩
  have hz := elementary_ge a (L+R i+C i)
  exact ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv h' ht h₃ h₄ hm
    (by omega) hn'

end Scales
end VASS.Ordinary.Raw.Terminal
