import Statements.IntervalPrices
import Proofs.Upper.LowPortions.Theorem

/-! The local offer description survives restriction to each
subinterval. FE (4.2) supplies the full-rank floor away from the
low cutoff, using the same distance at every cut. -/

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

theorem Market.sub (hm : Market G A V I D a b) (ha : a ≤ i) (hb : l ≤ b) :
    Market G A V I D i l :=
  ⟨hm.dim,hm.width,hm.updates,hm.small,hm.graphs.sub ha hb,
    fun k h₁ h₂ => hm.offers k (ha.trans h₁) (h₂.trans_le hb)⟩

theorem Market.movements (hm : Market G A V I D a b) (hp : AtCuts G A a b p) :
    ∀ z ∈ p, z ∈ V ∧ I.admits z := by
  induction hp with
  | nil => simp
  | cons hz hp ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact hm.offers _ le_rfl hp.le z hz
    exact ih (hm.sub (Nat.le_succ _) le_rfl) _ h

theorem Market.silent (hm : Market G A V I D a b) (hp : AtCuts G A a b p) :
    p.sum ∈ V :=
  RankEases.sum_mem fun _ h => (hm.movements hp _ h).1

theorem Market.admits (hm : Market G A V I D a b) (hp : AtCuts G A a b p) :
    I.admits p.sum := by
  have h : ∀ z ∈ p, I.admits z := fun _ hz => (hm.movements hp _ hz).2
  clear hp
  induction p with
  | nil => exact .zero _
  | cons z p ih =>
    rw [List.sum_cons]
    exact (h _ List.mem_cons_self).add (ih fun _ hz => h _ (List.mem_cons_of_mem _ hz))

theorem offered_silent (hg : cycleSpace G ≤ H) (h : OfferedAt G A i z) :
    z ∈ silentSpace H A.waiting :=
  silent_offers hg (show OfferedList G A i i [z] from .cons le_rfl le_rfl h (.nil le_rfl))
    z List.mem_cons_self

theorem Entry.market (h : Entry G A H Z P D L a b) (hg : cycleSpace G ≤ H)
    (hz : Z.Includes G A a b) :
    Market G A (silentSpace H A.waiting) Z.cone D a (b+1) :=
  ⟨h.dim,h.width,h.updates,h.small,h.graphs,fun _ ha hb _ hv =>
    ⟨offered_silent hg hv,hz _ ha (Nat.le_of_lt_succ hb) _ hv⟩⟩

theorem high_cuts :
    ∃ u, ∀ {d D P a b : ℕ} (G : List (Arc d)) (A : Chunk d)
      (V : Space d) (I : Letter d P) (T : Finset (Fin d)) (x : Stock d)
      (p : List (Stock d)),
      Market G A V I D a b → AtCuts G A a b p → Ledger.Paid T x p →
      Away V T x p (gap V T x) (2*(elementary u (d+D)+2)) := by
  obtain ⟨u,hu⟩ := offset_estimate
  refine ⟨u,?_⟩
  intro d D P a b G A V I T x p hm hc hp m h h₁ R hr he
  have hh := hu V T R (x+m.sum) hm.small hr he (hp m h)
  have hs : x+m.sum-x ∈ V := by
    rw [add_sub_cancel_left]
    exact RankEases.sum_mem fun _ hz => (hm.movements hc _ (h.subset hz)).1
  rw [gap_shift hs] at hh
  push_cast at h₁ hh
  by_contra! hlt
  have h₂ := mul_le_mul_of_nonneg_left hlt.le
    (show (0:ℝ) ≤ (elementary u (d+D) : ℝ)+2 by positivity)
  linarith only [h₁,hh,h₂]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
