import Proofs.Upper.ReservedQuiet.Policy

/-! Every failed proposal uses the original assignment at its
test, with the fraction proportional to the old number of visits.
The same fraction works for any quiet subword. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

open Alphabet

theorem guarded_test (hr : 3 ≤ r) (ih : Inherited e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (ht : Test d L P e μ) :
    SelectionTest (Z.policy G A (silentSpace H A.waiting) T L c (r-1))
      (unrestricted G A P) μ := by
  refine ⟨ht.increasing,ht.cap,ht.positive,?_⟩
  intro B h a b x cs hv hb hn hf _ hp hlen _ i l hi hl _ hz
  have h₀ := List.length_pos_of_ne_nil hn
  have hz' := (hz.cut hi (by omega : b ≤ l)).units h₀ hlen
  have ans := failed_plan (h := h) hr ih (scene_mono sc (square_le L)) (hs.mono (square_le L))
    hd hb hf (hv.source (hv.nonnil hn)) hp hz' (ht.failed B)
  exact (ans.mono hi (by omega)).relax le_rfl (Nat.le_mul_of_pos_left _ h₀) le_rfl le_rfl

theorem guarded_range (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hP : P ≤ L) (hk : 1 ≤ k)
    (hX : travelFactor d (L+1) k n ≤ price e' L)
    (hM : ∀ B, price f₀ ((L+1)*(L+1)+B) ≤ μ B)
    (hw : QuietAt r c f₀ g₀ e') (hR : Monotone R₀)
    (hv : Visits G A a b cs) (hn : cs.length ≤ L+1)
    (hp : Ledger.Paid T x (moves cs)) (hq : Quiet T (L+1) k n x cs)
    (hc : (Z.policy G A (silentSpace H A.waiting) T L c (r-1)).Accepts cs) :
    Query (Z.policy G A (silentSpace H A.waiting) T L c (r-1))
      x a b cs μ R₀ s₀ t₀ (elementary g₀ (d+P+Z.width)) := by
  by_cases hne : cs = []
  · subst cs
    cases hv
    exact Query.nil (fun _ hi => hp.start hi)
  obtain ⟨t,α,rfl,hat,_,_,hα,hf,he⟩ := quiet_input hq hk hn hv hne hp hX
  intro i j z _ _ hw'
  by_cases hz : Z.Ready G A (silentSpace H A.waiting) T x a t (moves cs) L
  · have h₀ := List.length_pos_of_ne_nil hne
    have h₁ : PoolsAt G A cs := hc.1 (by simp [policy])
    have h₂ : Subcones Z.cone cs := fun F hF z hz => (hc.2 F hF z hz).2
    have hL := square_le L
    obtain ⟨u,v,hwin,hans⟩ := hw G A H (Z.part (units L cs.length)) T x cs α R₀ (scene_mono sc hL) (hs.mono hL)
      hd (hP.trans hL) hat hv h₁ h₂ (hn.trans (Nat.succ_le_succ hL)) hp (hz.units h₀ hn)
      hα hf (he.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (price.mono le_rfl hL)) hα)) hR i j z hw'
    refine ⟨u,v,hwin,SelectionRule.under_iff.mpr fun _ => ?_⟩
    rw [one_mul] at hans
    exact policy_holds (hans.relax le_rfl (hM _) (hM _) le_rfl) h₀
  refine ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono _ (Nat.le_add_left ..)) _).trans hw'⟩,
      SelectionRule.under_iff.mpr fun _ => ?_⟩
  intro _ _ i l hi hl _ hz'
  exact (hz (hz'.cut hi (by omega))).elim

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
