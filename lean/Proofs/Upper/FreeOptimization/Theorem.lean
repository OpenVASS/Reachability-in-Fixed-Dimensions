import Proofs.Upper.FreeOptimization.Roof

/-! HR §3.1. Agreement on the older tests makes the payment
free even when there is no positive credit. -/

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

theorem Optimized.increase (h : Optimized G A Z V T x cs a b N W)
    (hN : N ≤ M) (hW : W ≤ K) : Optimized G A Z V T x cs a b M K := by
  obtain ⟨ds,p,q,α,n,hc,hb,hv,ha,hp,hs,hn,hα,hr,ht⟩ := h
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) hα.le
  exact ⟨ds,p,q,α,n,hc,hb,hv,ha,hp,hs,hn.trans (Nat.succ_le_succ hN),hα,
    fun u hu => (hr u hu).trans he,ht.trans he⟩

theorem free_optimization : FreeOptimization := by
  rintro hi ⟨g,hg⟩
  obtain ⟨c,_,hc⟩ := priced_portions hi
  refine ⟨max g c,fun w => ?_⟩
  obtain ⟨v,hv⟩ := hg w
  refine ⟨max v (w+1),?_⟩
  intro d D L a b P G A H Z T x cs sc hD V hT hab hcs hpool hsub hl hp hz β hβ hr ht
  rcases le_or_gt β Z.credit with h|h
  · exact (hv G A H Z T x cs sc hD hT hab hcs hpool hsub hl hp hz hβ h hr ht).increase
      (price.mono (le_max_left ..) le_rfl) (price.mono (le_max_left ..) le_rfl)
  have hm := hD.market sc.space hz.cover
  obtain ⟨hcom,p,hco,hcut,_⟩ := cut_words G A Z cs sc.run hcs hpool hsub hl
  have hb := exact_budget Z.cone hco.preserves
  have hz' := hz.reduce le_rfl le_rfl (y := x) (by simp) hb
  have hne : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty,rank_empty] at hT
    omega
  obtain ⟨q,⟨hq,hpaid,hbud,he⟩,n,hn,hs⟩ :=
    hc G A H Z T x p hm sc.space hD.visits hcom hne hcut (paid_coarsen hco hp) hz'.grant h
  have hfix : ∀ i ∈ Z.older, ((moves cs).sum - q.sum) i = 0 := by
    intro i hi
    rw [Pi.sub_apply,he i hi,hco.total,sub_self]
  have hv' : Revision Z V T (moves cs) q ((1-(1/2:ℝ))*Z.limit*Z.credit) :=
    ⟨hb.trans hbud, by
      rw [← hco.total]
      exact V.sub_mem (hm.silent hcut) (hm.silent hq),
      fun i hi => hfix _ (hz.grant.subset hi),.inl hfix⟩
  obtain ⟨m,hchg⟩ := change_nothing T cs
  refine optimized_of_budget hchg (exact_budget _ (.refl _)) hv' hq hpaid hs
    (hn.trans ((price.mono (le_max_right ..) le_rfl).trans (Nat.le_succ _))) hβ hr ht ?_
  have hcost : price w L + price w L ≤ price (max v (w+1)) L :=
    (price.add le_rfl le_rfl).trans (price.mono (le_max_right ..) le_rfl)
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) hβ.le

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
