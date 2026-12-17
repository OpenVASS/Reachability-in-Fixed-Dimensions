import Statements.Optimization
import Proofs.Upper.InternalReturn.Theorem

/-! Spend at most half the outside budget on the common
optimization. Split the other half among the child words. -/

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

theorem optimized_calls : OptimizedCalls := by
  intro d P D a b L N X r c f g u s w k o W G A H Z T x cs μ R V sc hD ho hrank hr
    hab hcom hz hop hX hW hfloor hlong ih h₁ h₂ hf hu hm hR
  obtain ⟨us,p,q,α,n,hc,hb,hrev,hcut,hpaid,hpieces,hn,hα,hroof,ht⟩ := hop
  let M := (L+1)*2
  have hl : L ≤ M := by unfold M;omega
  have hz' : (Z.part (1/2)).Ready G A V T x a b q M := by
    exact hz.portion (Finset.Subset.refl _) rfl le_rfl le_rfl (by simp) (hb.trans hrev.budget)
      (by norm_num) (by norm_num) (k := 2) (by norm_num) (Nat.le_succ _)
  have hD' := hD.interval (Z' := Z.part (1/2)) rfl le_rfl le_rfl hl
  have hcom' : Compatible (Z.part (1/2)) G A P M a (b+1) := by
    obtain ⟨ws,hv,hp,hs,hlen⟩ := hcom
    exact ⟨ws,hv,hp,hs,hlen.trans (Nat.succ_le_succ hl)⟩
  have h := piece_calls G A H (Z.part (1/2)) T x q α (W*α) μ R
    (scene_mono sc hl) hD' ho hrank hr hab hcom' hcut hz' hpaid hroof ht hpieces hn hX hα
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) hα.le)
    hfloor hlong ih h₁ h₂ hf hu hm hR
  refine ⟨us,p,hc,?_⟩
  exact paid_revision hz.funded (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hrev
    (h.relax (Nat.mul_le_mul_right k hn) (fun _ => le_rfl) fun _ => Nat.mul_le_mul_right _ hn)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
