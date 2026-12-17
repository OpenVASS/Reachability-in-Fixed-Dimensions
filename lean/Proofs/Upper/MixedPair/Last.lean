import Proofs.Upper.MixedPair.Native
import Proofs.Upper.OuterMiddle.Theorem

/-! Use the reported track to release a final visit into ordinary rank. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d r b L K N P M U l n : ℕ} {F : Journey d} {H : Space d} {s : Chain d}
  {e : Entry} {j : Job d} {R : Journey d → Prop}

theorem release_last : ∃ b, ∀ {d r L U : ℕ} (F : Journey d) (H : Space d)
    (J : Finset (Fin d)), d ≤ L → Used F L → cycleSpace F.graph ≤ H →
    dimension H = r → Responsive J H →
    (Divided F J U → LowerAt r F (elementary b (L+U))) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X h : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X h U →
      (cycleSpace A.core.graph ≠ H → LowerAt r F (elementary b (L+U))) ∧
      ∀ {l B E s K : ℕ} (T : Track d l),
        cycleSpace A.core.graph = H → l ≤ L+1 → B ≤ L →
        T.Realizes F.graph A.first A.middle A.last H B → Charge F H T E s K →
        LowerAt r F (elementary b (L+U+K+E)) := by
  obtain ⟨a,ha⟩ := outer_middle
  obtain ⟨b,hb⟩ := costs a 0
  refine ⟨b,?_⟩
  intro d r L U F H J hd hf he hh hr
  obtain ⟨divided,cut⟩ := ha (U := U) F H J hd hf he hr
  obtain ⟨hL,hN⟩ := basic_costs hb L U
  constructor
  · intro h
    exact lower_of_part (divided h) hh hL
      ((Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide)).trans hN)
  intro A W V X h hw hv hcut
  obtain ⟨proper,full⟩ := cut A W V X h hw hv hcut
  refine ⟨fun ne => lower_of_part (proper ne) hh hL hN,?_⟩
  rintro l B E s K T hm hl hB ht ⟨q,Z,_,hz,M,R,m,f,hrep,_,hu,hr',_,_⟩
  have hx : E ≤ elementary 0 (L+U+K+E) :=
    le_trans (by omega) (elementary_ge _ _)
  obtain ⟨_,hk,_,hs⟩ := hb d l L B 0 U M R E (L+U+K+E)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hx
  exact lower_of_part (full T Z m f hm hz ht hrep) hh hk
    ((Nat.mul_le_mul_right _ (show 2*l+2 ≤ 2*l+3 by omega)).trans hs)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
