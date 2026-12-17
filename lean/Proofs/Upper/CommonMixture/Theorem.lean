import Proofs.Upper.CommonMixture.Cost

/-! Place weight 1/(2(M+1)) on the average, with total
variation bounded by M times the low threshold. A high
original stock uses the retained part of the original plan. -/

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

theorem mixFactor_pos (d M K : ℕ) : 0 < mixFactor d M K := by
  unfold mixFactor
  positivity

theorem mixture_weights (M : ℕ) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β = 1 ∧ 1 ≤ (↑(2*(M+1)) : ℝ)*α ∧
      (↑(2*(M+1)) : ℝ)*β = 1 ∧ β*M ≤ 1 := by
  obtain ⟨α,β,ha,hb,he,hα,hβ⟩ := average_weights (2*M+1)
  refine ⟨α,β,ha,hb,he,?_⟩
  push_cast at hα hβ ⊢
  exact ⟨by linarith only [hα,Nat.cast_nonneg (α := ℝ) M],
    by linarith only [hβ],by linarith only [hβ,hb]⟩

theorem mixture_floor (hm : Together (scaled α p) (scaled β q) m)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : α+β = 1)
    (ha : 1 ≤ (↑(2*(M+1)) : ℝ)*α) (hb : (↑(2*(M+1)) : ℝ)*β = 1)
    (hp : Ledger.Paid T x p) (hq : Ledger.Paid T x q) (hlen : m.length = p.length)
    (hc : CoveredBy V T x p s good bad)
    (hlim : good.card ≤ 2^d*(M+1))
    (hl : ∀ w ∈ good, Raises w.tests x q s (good.card*K) w.first w.last) :
    MixedFloor V T x m bad (s / mixFactor d M K) := by
  let B := 2*(M+1)
  have hB : B ≤ mixFactor d M K := by
    unfold mixFactor
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hg : good.card*K*B ≤ mixFactor d M K := by
    unfold mixFactor
    rw [mul_comm _ B,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hlim.trans (Nat.le_succ _))) (Nat.le_succ _)
  intro i hi hout R hr hrank
  have ho := level_nonneg hp hr i
  have hn := level_nonneg hq hr i
  have hy : 0 ≤ levelAt R x m i := by
    rw [convex_level hm he]
    exact add_nonneg (mul_nonneg hα ho) (mul_nonneg hβ hn)
  apply (div_le_iff₀ (Nat.cast_pos.mpr (mixFactor_pos ..))).mpr
  rw [mul_comm]
  rcases le_or_gt s (levelAt R x p i) with hs|hs
  · apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) hy)
    rw [convex_level hm he,mul_add,← mul_assoc]
    exact hs.trans ((le_mul_of_one_le_left ho ha).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hβ hn))))
  obtain ⟨w,hw,hwR,hwi⟩ := hc R hr hrank i (hi.trans_eq hlen) hs
  have hgood := hw.resolve_right (fun h => hout w h hwi)
  have h₁ := hl w hgood i hwi.1 hwi.2
  rw [hwR] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) hy)
  rw [Nat.cast_mul,mul_assoc,convex_level hm he,mul_add,← mul_assoc (B:ℝ) β,hb,one_mul]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hα ho)))
    (Nat.cast_nonneg _))

theorem mix_at (hc : WindowsAt c) : MixAt c := by
  intro d P D a b M G A V I T x p s hm hp hpay hs ht K
  obtain ⟨good,bad,hcov,hlim,hb,hgood,hlow⟩ := hc G A V I T x p s hm hp hpay hs ht
  obtain ⟨q,hq,havg⟩ := average_windows hp hpay hgood
  obtain ⟨α,β,hα,hβ,he,h₁,h₂,h₃⟩ := mixture_weights M
  obtain ⟨m,hi,hjoint⟩ := convex_moves (unchanged I hp hpay) hq hα hβ he
  have hlen : m.length = p.length := Nat.add_left_cancel (hi.1.length.trans hp.length.symm)
  have hcost : β * travel Finset.univ p ≤ s := by
    apply (mul_le_mul_of_nonneg_left ht hβ).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hs.le h₃
  exact ⟨m,bad,hi,hb,hlow,mixture_floor hjoint hα hβ he h₁ h₂ hpay hq.2.1 hlen hcov hlim havg,
    mixture_cost hjoint hα hβ he hq.2.2.1 hcost⟩

theorem common_mixture : CommonMixture := by
  intro h
  obtain ⟨c,hc,h⟩ := low_windows h
  exact ⟨c,hc,mix_at h⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
