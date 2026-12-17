import Statements.CriticalRenewal
import Proofs.Upper.OffsetFloor.Theorem

/-! Choose the price of the two scales independently of the rank level,
and isolate the branch in which every tested movement is stationary. -/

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

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

variable {w₀ : ℕ}

theorem Scale.raise (h : Scale V T x m β B) (hb : B ≤ N) : Scale V T x m β N := by
  have h₁ : (B : ℝ)*β ≤ N*β := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) h.pos.le
  exact ⟨h.pos,h.offset,h.floor,h.kind,fun p hp => (h.roof p hp).trans h₁,h.bound.trans h₁⟩

theorem scales (w : ℕ) : ∃ u, ∀ {d L : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (m : List (Stock d)) (α : ℝ), d ≤ L → SmallKernel V L → (∀ z ∈ m, z ∈ V) →
    Ledger.Paid T x m → 0 < gap V T x → 0 < α → Ledger.Floor T x m α →
    travel T m ≤ (price w L : ℝ)*α → ∃ β, Scale V T x m β (price u L) := by
  obtain ⟨j,hj⟩ := offset_floor
  have e₁ := elementary_start (id : ℕ → ℕ)
  have h₁ := (Bounds.Within.const 2).mul (((e₁.add e₁).elementary j).add (.const 2))
  obtain ⟨g,hg⟩ := h₁.mul ((Bounds.Within.const 1).add ((Bounds.Within.const 2).mul e₁))
  refine ⟨w+g+2,?_⟩
  intro d L V T x m α hd hV hm hp ho hα hf ht
  let F := price w L
  have hL := price.base w L
  have hb : 2*(elementary j (d+L)+2)*(1+2*F) ≤ price (w+g+2) L := by
    apply le_trans _ (show elementary g F ≤ price (w+g+2) L from
      selectionCost.compose (by decide) le_rfl le_rfl)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (elementary_mono _ (Nat.add_le_add (hd.trans hL) hL)) _))).trans (hg F)
  rcases hj V T x m α (F := F) hV hm hp hα hf ht with ⟨β,hβ,hf,hr,hb'⟩|⟨hg,hf,hr,hb'⟩
  · exact ⟨β,Scale.raise ⟨hβ,ho,hf T (Finset.Subset.refl T) rfl,.inl hf,hr,hb'⟩ hb⟩
  exact ⟨_,Scale.raise ⟨hg,ho,hf,.inr rfl,hr,hb'⟩ hb⟩

theorem at_rest (hp : Ledger.Paid T x m) (ht : travel T m ≤ 0) :
    FreeOrder (T \ ∅) x m := by
  intro i hi
  have hi' := (Finset.mem_sdiff.mp hi).1
  linarith only [(le_travel hi' m).trans ht,(abs_le.mp (abs_sum m i)).1,hp.start hi']

theorem at_zero (hr : 3 ≤ r) (ih : Joint e c (r-1)) (sc : Scene G A H L)
    (hd : rankOn H A.waiting + 2 ≤ 2*r) (hb : b ≤ A.word.length)
    (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m)
    (ht : travel T m ≤ 0) (hX : price e L ≤ X) :
    Plan G A T x a b m c (r-1) X X h := by
  have hr' : Base (r-1) (rankOn H A.waiting) (silentSpace H A.waiting) ∅ := by
    unfold Base
    rw [rank_empty]
    omega
  exact (ih.1 G A H ∅ x m sc hr' hb ho (hp.sub (Finset.empty_subset _)) hX).restore
    (at_rest hp ht)

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
