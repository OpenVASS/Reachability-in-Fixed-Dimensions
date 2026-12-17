import Statements.LocalQuiet
import Proofs.Upper.LocalInheritance.Theorem

/-! Supply cut graphs to a selection policy only on the
interval on which it answers. Every split inherits them.
A query outside this interval has no obligation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}

variable {Q₀ : SelectionRule G A T} {E₀ : Entrances G A P}

def localize (Q₀ : SelectionRule G A T) (D : ℕ) : SelectionRule G A T where
  answer x a b n M h m := CutGraphs G A D a b → Q₀.answer x a b n M h m
  direct := fun hd _ => Q₀.direct hd
  relax := fun hm ht ha hd => Q₀.relax hm ht (ha hd)
  append := fun ha hb h₁ h₂ hd =>
    Q₀.append ha hb (h₁ (hd.sub le_rfl hb)) (h₂ (hd.sub ha le_rfl))
  allowed := Q₀.allowed
  transfer := fun he hv hp hd => Q₀.transfer he hv (hp hd)

theorem local_test (ht : SelectionTest Q₀ E₀ μ) : SelectionTest (localize Q₀ D) E₀ μ :=
  ⟨ht.increasing,ht.cap,ht.positive,fun hv hl hn hf hx hp _ => ht.failed hv hl hn hf hx hp⟩

theorem local_query (hq : CutGraphs G A D a b → Query Q₀ x a b cs μ R₀ i l k) :
    Query (localize Q₀ D) x a b cs μ R₀ i l k := by
  intro u v z hu hv hw
  by_cases hd : CutGraphs G A D a b
  · obtain ⟨u',v',h₁,h₂⟩ := hq hd u v z hu hv hw
    exact ⟨u',v',h₁,SelectionRule.under_iff.mpr fun hh _ => SelectionRule.under_iff.mp h₂ hh⟩
  exact ⟨u,v,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono _ (Nat.le_add_left ..)) _).trans hw⟩,
      SelectionRule.under_iff.mpr fun _ hd' => (hd hd').elim⟩

open Reservation (policy guarded_test policy_holds policy_accepts square_le)

theorem guarded_range (sc : Scene G A H L)
    (hd₀ : d ≤ D) (hP₀ : P ≤ D) (hw₀ : Z.width ≤ D+1) (hD : D ≤ L)
    (hu : BoundUpdates G D) (hs : SmallKernel (silentSpace H A.waiting) D)
    (hcut : CutGraphs G A D a b)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hk : 1 ≤ k)
    (hX : travelFactor d (L+1) k n ≤ price s L)
    (hM : ∀ B, price f ((L+1)*(L+1)+B) ≤ μ B)
    (hw : QuietAt r c f g s) (hR : Monotone R₀)
    (hv : Visits G A a b cs) (hn : cs.length ≤ L+1)
    (hp : Ledger.Paid T x (moves cs)) (hq : Quiet T (L+1) k n x cs)
    (hc : (Z.policy G A (silentSpace H A.waiting) T L c (r-1)).Accepts cs) :
    Query (Z.policy G A (silentSpace H A.waiting) T L c (r-1))
      x a b cs μ R₀ s₀ t₀ (price g D) := by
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
    obtain ⟨u,v,hwin,hans⟩ := hw G A H (Z.part (units L cs.length)) T x cs α R₀ (scene_mono sc hL)
      (D := D) ⟨hd₀,hP₀,hw₀,hD.trans hL,hu,hs,hcut⟩ hd hat hv h₁ h₂
      (hn.trans (Nat.succ_le_succ hL)) hp (hz.units h₀ hn)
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

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
