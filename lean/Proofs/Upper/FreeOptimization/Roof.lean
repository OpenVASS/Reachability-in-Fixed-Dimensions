import Statements.FreeOptimization
import Proofs.Upper.IntervalPrices.Theorem
import Proofs.Upper.Optimization.Theorem

/-! Both kinds of replacement preserve the variation bound.
The old opening and that variation control the new roof. -/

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
variable {w₀ : ℕ} {Γ' : Finset (Letter d P)}
variable {B₀ Y₀ : ℕ}
variable {e₀ f₀ f₁ j₁ b₁ : ℕ}
open Linear.Selection
variable {J₀ : Letter d B₀} {O : Finset (Fin d)}
    {Λ₀ : Finset (Fee d B₀)} {ls : List Unit}
variable {r₀ r₁ r₂ τ₀ θ κ : ℝ} {p₀ p₁ q₀ q₁ : List (Stock d)}
    {w' w'' : ℕ → ℝ} {v₁' v₂' : Stock d}
variable {h₀ h₁ : ℕ} {s₂ s₃ s₄ s₅ : List (Stock d)}

theorem budget_expense (hb : Budget I p q) : expense q ≤ expense p := by
  intro i
  apply le_trans _ (hb.2.2 i)
  rw [expense_append, Pi.add_apply]
  exact le_add_of_nonneg_right (expense_nonneg ..)

theorem budget_travel (hb : Budget I p q) (T : Finset (Fin d)) :
    travel T q ≤ travel T p :=
  mass_le (fun i _ => budget_expense hb i)

theorem roof_after (hb : Budget I p q) (hr : Roof T x p α)
    (ht : travel T p ≤ β) : Roof T x q (α+β) := by
  have h : mass T x ≤ α := by simpa using hr _ List.nil_prefix
  intro u hu
  have h' := (abs_le.mp ((prefix_mass hu T x).trans ((budget_travel hb T).trans ht))).2
  linarith only [h,h']

theorem change_nothing (T : Finset (Fin d)) (cs : List (Visit d P)) :
    ∃ p, Changes T cs cs p := by
  induction cs with
  | nil => exact ⟨[],.nil⟩
  | cons E cs ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨_,hp.cons (C := E) (exact_budget E.letter (.refl _)) (by simp)⟩

theorem optimized_of_budget (h : Changes T cs ds m) (hb : Budget Z.cone (moves cs) (moves ds))
    (hv : Revision Z V T (moves ds) q ((1-(1/2:ℝ))*Z.limit*Z.credit))
    (hc : AtCuts G A a (b+1) q) (hp : Ledger.Paid T x q)
    (hs : Pieces V T α x q n) (hn : n ≤ N+1) (ha : 0 < α)
    (hr : Roof T x (moves cs) (K * β)) (ht : travel T (moves cs) ≤ K * β)
    (hw : K * β + K * β ≤ W * α) : Optimized G A Z V T x cs a b N W := by
  have hq := hb.trans hv.budget
  refine ⟨ds,m,q,α,n,h,hb,hv,hc,hp,hs,hn,ha,fun u hu => (roof_after hq hr ht _ hu).trans hw,
    (budget_travel hq _).trans (ht.trans ?_)⟩
  exact (le_add_of_nonneg_right ((travel_nonneg ..).trans ht)).trans hw

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
