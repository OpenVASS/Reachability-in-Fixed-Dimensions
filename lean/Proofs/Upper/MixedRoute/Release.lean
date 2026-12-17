import Proofs.Upper.MixedRoute.Task
import Proofs.Upper.MixedRoute.Four

/-! In a batch the two scans and the track are already specified.
Use that same track and its actual error on a rank-four report. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Ordered Linear.Grouping

theorem last_release : ∃ b, ∀ {d L U : ℕ} (F : Journey d) (H : Space d)
    (J : Finset (Fin d)), d ≤ L → Used F L → cycleSpace F.graph ≤ H →
    dimension H = 4 → Responsive J H →
    (Divided F J U → Lower F (elementary b (L+U))) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X h : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X h U →
      (cycleSpace A.core.graph ≠ H → Lower F (elementary b (L+U))) ∧
      ∀ {l B E s K : ℕ} (T : Track d l),
        cycleSpace A.core.graph = H → l ≤ L+1 → B ≤ L →
        T.Realizes F.graph A.first A.middle A.last H B → Charge F H T E s K →
        Lower F (elementary b (L+U+K+E)) := by
  obtain ⟨a,ha⟩ := outer_middle
  obtain ⟨b,hb⟩ := costs a 0
  refine ⟨b,?_⟩
  intro d L U F H J hd hf he hh hr
  obtain ⟨divided,cut⟩ := ha (U := U) F H J hd hf he hr
  obtain ⟨hL,hN⟩ := basic_costs hb L U
  constructor
  · intro h
    exact lower_of_part (divided h) hh hL
      ((Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide)).trans hN)
  intro A W V X h hw hv hcut
  obtain ⟨proper,full⟩ := cut A W V X h hw hv hcut
  refine ⟨fun ne => lower_of_part (proper ne) hh hL hN,?_⟩
  rintro l B E s K T hm hl hB ht ⟨r,Z,_,hz,M,R,m,f,hrep,_,hu,hr',_,_⟩
  have hx : E ≤ elementary 0 (L+U+K+E) :=
    le_trans (by omega) (elementary_ge _ _)
  obtain ⟨_,hk,_,hs⟩ := hb d l L B 0 U M R E (L+U+K+E)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hx
  exact lower_of_part (full T Z m f hm hz ht hrep) hh hk
    ((Nat.mul_le_mul_right _ (show 2*l+2 ≤ 2*l+3 by omega)).trans hs)

end VASS.Ordinary.Raw.Terminal.Mixed
