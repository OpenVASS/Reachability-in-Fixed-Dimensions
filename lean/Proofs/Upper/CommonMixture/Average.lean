import Proofs.Upper.CommonMixture.Combine

/-! Average one alternative per successful interval. A reading
on any one interval retains its own contribution, regardless of
the other alternatives chosen. -/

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

theorem unchanged (I : Letter d P) (hp : AtCuts G A a b p) (h : Ledger.Paid T x p) :
    Improves G A I T T x a b p p :=
  ⟨hp,h,exact_budget _ (.refl _),fun _ _ => rfl⟩

theorem average_weights (n : ℕ) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β = 1 ∧ (n+1:ℝ)*α = n ∧ (n+1:ℝ)*β = 1 := by
  have h : 0 < (n+1:ℝ) := by positivity
  exact ⟨n/(n+1:ℝ),1/(n+1:ℝ),div_nonneg (Nat.cast_nonneg _) h.le,
    div_nonneg zero_le_one h.le,by rw [← add_div,div_self h.ne'],
    mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne'⟩

theorem average_level (h : Together (scaled α p) (scaled β q) m)
    (he : α+β = 1) (ha : (n+1:ℝ)*α = n) (hb : (n+1:ℝ)*β = 1)
    (K : ℕ) (R : Finset (Fin d)) (x : Stock d) (i : ℕ) :
    (↑((n+1)*K) : ℝ) * levelAt R x m i =
      (↑(n*K) : ℝ) * levelAt R x p i + K * levelAt R x q i := by
  rw [convex_level h he]
  push_cast
  rw [mul_comm ((n:ℝ)+1),mul_assoc,mul_add,← mul_assoc ((n:ℝ)+1),ha,
    ← mul_assoc ((n:ℝ)+1),hb,one_mul,mul_add,← mul_assoc, mul_comm (K:ℝ) n]

theorem average_windows (hp : AtCuts G A a b p) (hpay : Ledger.Paid T x p)
    (hh : ∀ w ∈ good, w.tests ⊆ T ∧ CanRaise G A I T w.tests x a b p s K w.first w.last) :
    ∃ q, Improves G A I T T x a b p q ∧
      ∀ w ∈ good, Raises w.tests x q s (good.card*K) w.first w.last := by
  classical
  induction good using Finset.induction_on with
  | empty => exact ⟨p,unchanged I hp hpay,by simp⟩
  | @insert w good hw ih =>
    obtain ⟨q,hq,hprev⟩ := ih (fun _ h => hh _ (Finset.mem_insert_of_mem h))
    obtain ⟨_,r,hr,hnew⟩ := hh w (Finset.mem_insert_self ..)
    obtain ⟨α,β,ha,hb,he,hα,hβ⟩ := average_weights good.card
    obtain ⟨m,hm,ht⟩ := convex_moves hq hr ha hb he
    refine ⟨m,hm,?_⟩
    intro z hz i hi hj
    have hp' := level_nonneg hq.2.1 (hh _ hz).1 i
    have hr' := level_nonneg hr.2.1 (hh _ hz).1 i
    rw [Finset.card_insert_of_notMem hw, average_level ht he hα hβ]
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (hnew _ hi hj).trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp'))
    exact (hprev _ hz _ hi hj).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr'))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
