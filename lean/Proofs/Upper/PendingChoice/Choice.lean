import Statements.PendingChoice
import Proofs.Upper.CreditMarks.Theorem

/-! Nested choices may be concatenated, with separate costs
for the current test count and the number of later sites. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)

namespace PendingChoice

theorem relax (hp : PendingChoice G A Z V T funds δ x a b m c j μ R₀ k n)
    (hk : k ≤ k') (hn : n ≤ n') :
    PendingChoice G A Z V T funds δ x a b m c j μ R₀ k' n' := by
  intro s t z hw
  obtain ⟨i,l,h₁,h₂⟩ := hp s t z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) s).trans hw)
  exact ⟨i,l,h₁,h₂.relax le_rfl (Nat.mul_le_mul_right _ hn) le_rfl le_rfl⟩

theorem fixed (h : ∀ i l, PendingPlan G A Z V T funds δ x a b m c j
    (n*μ (R₀ i)) (μ (R₀ i)) (R₀ l)) :
    PendingChoice G A Z V T funds δ x a b m c j μ R₀ k n := by
  intro s t z hw
  exact ⟨s,t,⟨le_rfl,le_rfl,
    (Nat.add_le_add_left (Scan.width_mono _ (Nat.le_add_left z k)) _).trans hw⟩,h s t⟩

theorem join
    (h₁ : PendingChoice G A (Z.part α) V T funds δ (σ • x) a i (scaled σ p) c j μ R₀ k n)
    (h₂ : PendingChoice G A (Z.part β) V T funds ε
      (σ • (x+p.sum)) i b (scaled σ q) c j μ R₀ k' n')
    (hM : Monotone μ) (hR : Monotone R₀) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    PendingChoice G A (Z.part (α+β)) V T funds (δ+ε) (σ • x)
      a b (scaled σ (p++q)) c j μ R₀ (k+k') (n+n') := by
  intro X Y z hw
  rw [Nat.add_assoc] at hw
  obtain ⟨u,v,⟨hu,hv,hw'⟩,hl⟩ := h₁ X Y (k'+z) hw
  obtain ⟨s,t,⟨hs,ht,hw''⟩,hr⟩ := h₂ u v z hw'
  have h := hM (hR hs)
  refine ⟨s,t,⟨hu.trans hs,ht.trans hv,hw''⟩,?_⟩
  rw [Nat.add_mul]
  exact (hl.relax le_rfl (Nat.mul_le_mul_left _ h) h (hR ht)).join_scaled hr
    le_rfl hδ hε hα hβ

end PendingChoice

theorem pending_trial : PendingTrial := by
  intro d P a b c j k n u G A Z V T bs δ x m μ R hR hs hf s t z hw
  rw [show k+1+z = k+z+1 by omega] at hw
  have hh := StockPath.bisect _ _ _ _ hw
  let v := s + Scan.width d (k+z)
  by_cases h : AllRaised G A (R v) u
  · obtain ⟨i,l,⟨hi,hl,hw'⟩,hp⟩ := hs (fun j => R (min j v))
      (fun _ _ he => hR (min_le_min_right _ he))
      (fun _ _ hi => (h _ hi).lower (hR (min_le_right ..))) s v z le_rfl
    have h₁ : i ≤ v := ((Nat.le_add_right ..).trans hw').trans hl
    have h₂ : v ≤ t := (Nat.le_add_right ..).trans hh
    simp only [min_eq_left h₁,min_eq_left hl] at hp
    exact ⟨i,l,⟨hi,hl.trans h₂,hw'⟩,hp⟩
  obtain ⟨i,l,⟨hi,hl,hw'⟩,hp⟩ := hf (fun j => R (max j v))
    (fun _ _ he => hR (max_le_max_right _ he)) (by simpa using h) v t z hh
  have h₁ : v ≤ l := hi.trans ((Nat.le_add_right ..).trans hw')
  simp only [max_eq_left hi,max_eq_left h₁] at hp
  exact ⟨i,l,⟨(Nat.le_add_right ..).trans hi,hl,hw'⟩,hp⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
