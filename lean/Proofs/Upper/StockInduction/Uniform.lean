import Statements.StockInduction
import Proofs.Upper.StockBases.Theorem

/-! Choose both parameters of the test count before seeing the
cost of inherited selection. Their uniformity is essential for
closing the induction in the index. -/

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

theorem uniform_rules : UniformRules := by
  rintro ⟨m,hopt⟩ s
  obtain ⟨w,hg⟩ := variable_guard
  obtain ⟨b,hb⟩ := stock_bases s
  obtain ⟨t,ht⟩ := hb w
  obtain ⟨v,hv⟩ := hopt t
  obtain ⟨g,hf⟩ := floor_renewal s
  obtain ⟨a,ha⟩ := prior (s+g)
  refine ⟨m,b+a,?_⟩
  intro e u
  obtain ⟨f₀,c₀,hbase⟩ := ht e u
  obtain ⟨f₁,hfloor⟩ := hf e v u
  obtain ⟨f₂,_,hcost⟩ := Reservation.test_size e
  let f := u+f₀+f₁+f₂
  refine ⟨f,c₀,?_⟩
  intro r c hr hc ih hlong
  refine ⟨w,t,hr,ih.2,hg,⟨b,f₀,Nat.le_add_right ..,by unfold f;omega,
    hbase r c hr hc ih hlong⟩,?_,v,u,s,f₁,g,hv,hlong,hfloor r c hr ih hlong,
    by unfold f;omega,by unfold f;omega,?_⟩
  · intro d L P hd hp h
    have hh := hcost d L P hd hp
    have ht := price.mono (show f₂ ≤ f by unfold f;omega) (le_refl (L+h))
    exact ⟨(hh.positive h).trans ht,(hh.cap h).trans ht,(hh.failed h).trans ht⟩
  intro d P D W hd hp hw
  have h := (ha d P W D hd hp hw).trans (price.mono (Nat.le_add_left a b) le_rfl)
  exact ⟨(elementary_mono _ (Nat.le_add_right ..)).trans
    ((Budget.elementary_index (Nat.le_add_right s g) _).trans h),
    (Budget.elementary_index (Nat.le_add_left g s) _).trans h⟩

theorem StockRules.test (h : StockRules r c e w₀ t₀ m₀ B₀ f)
    (hd : d ≤ L) (hP : P ≤ L) (hL : L ≤ Y₀) (hY : 1 ≤ Y₀)
    (hm : Monotone μ) (hμ : ∀ i, capacity f Y₀ o i ≤ μ i) : Reservation.Test d L P e μ := by
  have hc (i) := (capacity_lower hY hL (le_refl f) i).trans (hμ i)
  exact ⟨hm,fun i => (h.costs d L P hd hP i).2.1.trans (hc i),
    fun i => (h.costs d L P hd hP i).1.trans (hc i),
    fun i => (h.costs d L P hd hP i).2.2.trans (hc i)⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
