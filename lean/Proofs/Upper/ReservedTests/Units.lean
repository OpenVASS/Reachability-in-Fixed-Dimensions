import Proofs.Upper.ReservedTests.Store

/-! Equal pieces of the deposit. Each individual call needs a
quadratic bound on the reciprocals. We restrict the original
permission along the word before taking these fractions. -/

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
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

theorem scene_mono (sc : Scene G A H L) (hl : L ≤ M) : Scene G A H M :=
  ⟨sc.dim.trans hl,sc.length.trans hl,fun e he i => (sc.updates e he i).trans hl,
    sc.space,sc.run,fun i hi => (sc.entry i hi).trans hl,sc.active⟩

theorem Ready.left (hz : Z.Ready G A V T x a b (p++q) L)
    (hi : i ≤ b) (hq : OfferedList G A a b q) :
    Z.Ready G A V T x a i p L := by
  have hb : Budget Z.cone (p++q) p :=
    budget_iff.mpr (by rw [spent_append]; exact le_add_of_nonneg_right (spent_nonneg (hz.cover.sum hq)))
  simpa using hz.portion (Finset.Subset.refl T) rfl le_rfl hi
    (y := x) (by simp) hb zero_lt_one le_rfl (k := 1) (by simp) (M := L) (by simp)

theorem Ready.right (hz : Z.Ready G A V T x a b (p++q) L)
    (hi : a ≤ i) (hp : OfferedList G A a b p) (hv : p.sum ∈ V) :
    Z.Ready G A V T (x+p.sum) i b q L := by
  have hb : Budget Z.cone (p++q) q :=
    budget_iff.mpr (by rw [spent_append]; exact le_add_of_nonneg_left (spent_nonneg (hz.cover.sum hp)))
  simpa using hz.portion (Finset.Subset.refl T) rfl hi le_rfl
    (y := x+p.sum) (by simpa using hv) hb zero_lt_one le_rfl (k := 1)
    (by simp) (M := L) (by simp)

noncomputable def units (L n : ℕ) : ℝ := n / (L+1 : ℝ)

theorem units_add (L n k : ℕ) : units L (n+k) = units L n + units L k := by
  simp [units,add_div]

theorem units_nonneg (L n : ℕ) : 0 ≤ units L n := by unfold units; positivity

theorem units_le (hl : n ≤ L+1) : units L n ≤ 1 := by
  rw [units,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hl

theorem units_bound (hn : 1 ≤ n) : 1 ≤ ((L+1 : ℕ) : ℝ)*units L n := by
  push_cast
  rw [units,mul_div_cancel₀ _ (by positivity)]
  exact_mod_cast hn

theorem square_le (L : ℕ) : L ≤ (L+1)*(L+1) :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem Ready.units (hz : Z.Ready G A V T x a b p L)
    (hn : 1 ≤ n) (hl : n ≤ L+1) :
    (Z.part (units L n)).Ready G A V T x a b p ((L+1)*(L+1)) := by
  apply hz.portion (Finset.Subset.refl T) rfl le_rfl le_rfl (by simp)
    (budget_iff.mpr le_rfl) _ (units_le hl) (units_bound hn) (Nat.le_succ _)
  unfold Reservation.units
  positivity

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
