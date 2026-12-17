import Proofs.Upper.EvenPrices.Uniform

/-! Divide the positive affine distance by a predetermined
factor. The resulting small threshold pays for the mixture
and one change per exception. Keep half of the budget for
the applications of renewal on the new pieces. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}
    {i₀ i₁ i₂ j₀ j₁ j₂ c₀ c₁ : ℕ} {u₀ v₀ : List (Stock d)}
    {g f W W₀ J₀ B₀ U₀ K₀ : ℕ}

namespace Credit

theorem factor_pos (L J K : ℕ) : 0 < factor L J K := by
  unfold factor
  positivity

theorem scale_down (h : 0 < β) (hn : 0 < n) :
    0 < β/n ∧ β/n ≤ β ∧ (n:ℝ)*(β/n) = β := by
  have h' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos h h',div_le_self h.le h₁,mul_div_cancel₀ β h'.ne'⟩

theorem pays (hβ : 0 < β) (hγ : β ≤ γ) (hl : 1 ≤ (L+1:ℝ)*ρ)
    (hB : (factor L J₀ K:ℝ)*s = β) :
    s + J₀ * ((↑(2*K+1) : ℝ) * s) ≤ (1-1/2)*ρ*γ := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(L+1:ℝ) by positivity)
  calc
    _ = (factor L J₀ K:ℝ)*s := by unfold factor; push_cast; ring
    _ = β := hB
    _ ≤ γ := hγ
    _ ≤ (L+1:ℝ)*ρ*γ := le_mul_of_one_le_left (hβ.le.trans hγ) hl
    _ = _ := by ring

theorem total_bound (hb : Budget I p q) (hr : Roof T x p (W*β))
    (ht : travel T p ≤ W*β) (hs : s ≤ β) (hβ : 0 < β) (hB : (B:ℝ)*s = β)
    (he : Economical V T x q s K) :
    travel Finset.univ q ≤ capacity K W B * s := by
  have h₀ : (W:ℝ)*β + W*β ≤ (↑(W+W+1) : ℝ)*β := by
    push_cast
    linarith only [hβ]
  have h₁ : s ≤ (↑(W+W+1) : ℝ)*β := hs.trans
    (le_mul_of_one_le_left hβ.le (by exact_mod_cast Nat.succ_pos (W+W)))
  have hh := he.total h₁ (fun u hu => (roof_after hb hr ht u hu).trans h₀)
  rw [capacity,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,hB]
  exact hh

theorem window_roof (hw : w.low V T x p s) :
    Roof w.tests (x+(p.take w.first).sum) (segment p w.first w.last) (2*s) := by
  intro u hu
  rw [segment_level hu]
  have hl := hu.length_le
  rw [segment_length p hw.2.2.2.1] at hl
  have h := hw.2.2.1
  exact hw.2.2.2.2 _ ⟨Nat.le_add_right ..,by omega⟩

theorem window_variation (hw : w.low V T x p s) (hs : 0 < s)
    (he : Economical V T x p s K)
    (hv : ∀ i j, travel Finset.univ (segment q i j) ≤ travel Finset.univ (segment p i j) + s) :
    travel Finset.univ (segment q w.first w.last) ≤ (↑(2*K+1) : ℝ)*s := by
  have h := he w.tests hw.1 hw.2.1 _ _ _ (segment_split p hw.2.2.1).symm (2*s)
    (by linarith only [hs]) (window_roof hw)
  apply (hv _ _).trans
  push_cast
  linarith only [h]

theorem ratio_bound (hs : (B:ℝ)*s = β) (hα : (K:ℝ)*α = s)
    (hw : (W+W)*B*K ≤ U) (ha : 0 ≤ α) : W*β + W*β ≤ U*α := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) ha)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,mul_assoc,mul_assoc,hα,hs,add_mul]

end Credit

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
