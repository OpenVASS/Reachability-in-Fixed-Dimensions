import Statements.EvenOptimization
import Proofs.Upper.StockInduction.Theorem

/-! At the root of the induction there are at most d stock
tests. The test count depends on D and the site bound on L.
The last alphabet enlargement is done just once. -/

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

theorem from_optimization : FromOptimization := by
  intro h s
  obtain ⟨m,B,hu⟩ := uniform_rules h s
  obtain ⟨g,hg⟩ := recursive_costs.2.2.1 m B
  obtain ⟨g',hg'⟩ := enlarge_word g
  refine ⟨g',?_⟩
  intro e u
  obtain ⟨f,c₀,hf⟩ := hu e u
  obtain ⟨v,hv⟩ := recursive_costs.2.2.2 m f
  obtain ⟨v',hv'⟩ := hg' v
  refine ⟨v',c₀,?_⟩
  intro r c hr hc ih hlong
  obtain ⟨w,t,h₀⟩ := hf r c hr hc ih hlong
  apply hv' r c
  intro d D L a b P G A H Z T x cs R sc hD V hd hab hcs hpool hsub hn hp hz hR
  let Y := room (price m D) L d
  have hT : T.card ≤ d := by simpa using Finset.card_le_univ T
  have h₁ := stock_induction (o := d) (Y := Y) G A H R h₀ le_rfl hR
    sc hD hT hd hab hcs hpool hsub hn hp hz
  have h₂ h := hv d D L h sc.dim hD.size
  exact h₁.relax (hg d P D hD.dim hD.visits) h₂ (fun _ => Nat.mul_le_mul_left _ (h₂ _))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

theorem even_from_optimization : EvenFromOptimization :=
  fun h => even_from_local_word (Raw.Terminal.Redemption.Plain.HR.from_optimization h)

end VASS.Ordinary
