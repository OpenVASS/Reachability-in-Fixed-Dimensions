import Proofs.Upper.LocalQuiet.Policy

/-! Once the reserved cones contain all letters, apply the
guarded alphabet induction. The largest test count is a
level-three function of the entering data. -/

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

theorem letters (g : ℕ) :
    ∃ k, ∀ d P D, d ≤ D → P ≤ D →
      testCost d (price g D) (Fintype.card (Letter d P)) ≤ price k D := by
  let I := {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2}
  let x (p : I) := p.val.2.2
  have h := RR.start x
  have hd : Within (RR.family x) (fun p => p.val.1) := h.lower fun p => p.property.1
  have hp : Within (RR.family x) (fun p => p.val.2.1) := h.lower fun p => p.property.2
  have hc : Within (RR.family x) (fun p => Fintype.card (Letter p.val.1 p.val.2.1)) :=
    (Letter.bound hd hp).lower (fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have h₀ := (((Within.const 2).mul hd).add (.const 2)).mul
    ((hd.add (RR.nested h g)).add (.const 4))
  obtain ⟨k,hk⟩ := h₀.pow (hc.add (.const 1))
  exact ⟨k,fun d P D hd hp => hk ⟨(d,P,D),hd,hp⟩⟩

def RestrictedAt (r c f g : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    rankOn H A.waiting + rankOn V T ≤ 2*r →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    Monotone R → Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun B => price f (L+B)) R (price g D) 1

theorem restrict_step (g : ℕ) :
    ∃ g' w, ∀ e f, ∃ f', ∀ r c, 3 ≤ r → Reservation.Inherited e c (r-1) →
      QuietAt r c f g w → RestrictedAt r c f' g' := by
  obtain ⟨u,hu,hK⟩ := uniform_retention
  obtain ⟨v,hv⟩ := guarded_visits
  obtain ⟨w,_,hcap⟩ := spare_cost u v 0 0
  obtain ⟨g',hg⟩ := letters g
  refine ⟨g',w,?_⟩
  intro e f
  obtain ⟨s,hs,ht,hM⟩ := Reservation.policy_cost e f
  refine ⟨s+1,?_⟩
  intro r c hr ih rule d D L a b P G A H Z T x cs R sc hD V hd hab hcs hpool hsub hn hp hz hR
    p q z hl
  have hP := hD.visits.trans hD.size
  have hsm := hD.small.mono hD.size
  let K := price u L
  let B := localize (Z.policy G A V T L c (r-1)) D
  let μ := fun t => price s (L+t)
  have h₀ : 1 ≤ K := (show 1 ≤ L+u by omega).trans (selectionCost.ge ..)
  have h₁ := hK G A T P L sc.dim hP sc.length sc.updates
  have h₂ : SelectionTest B (unrestricted G A P) μ :=
    local_test (Reservation.guarded_test hr ih sc hsm hd (ht _ _ _ sc.dim hP))
  have h₃ : (Z.policy G A V T L c (r-1)).Accepts cs :=
    Reservation.policy_accepts hcs hpool hsub sc.space
  have htest := hg d P D hD.dim hD.visits
  obtain ⟨i,l,hwin,ans⟩ := hv G A T B (unrestricted G A P) (L+1) K
    (price g D) μ R p q h₂ hR h₀ h₁
    (fun _ _ _ _ hv hn _ hp hq hc => local_query fun hcut =>
      guarded_range sc hD.dim hD.visits hD.width hD.size hD.updates hD.small hcut hd h₀
        (hcap d P L sc.dim hP).2.1 (hM L) rule hR hv hn hp hq hc)
    a _ x cs hcs hn trivial hp h₃ p q z le_rfl le_rfl
    ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right htest _)) _).trans hl)
  have h := ans hD.graphs hn (h₃.source hcs) a b le_rfl le_rfl hab hz
  refine ⟨i,l,hwin,?_⟩
  rw [one_mul]
  exact (h.widen hz (units_nonneg ..) (units_le hn)).relax le_rfl
    (price.mul (hn.trans ((show L+1 ≤ L+R i+s by omega).trans (selectionCost.ge ..))) le_rfl)
    (price.mono (Nat.le_succ _) le_rfl) le_rfl

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
