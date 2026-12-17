import Proofs.Upper.LowPortions.Passage

/-! Concatenate all the normalized passages before invoking
the one-maximum estimate. This gives a bound independent of
the total variation of the original word. -/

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

theorem next_pass (ht : T.Nonempty) (hβ : 0 < β) (hp : Ledger.Paid T x p)
    (hf : Ledger.Floor T x p β) (ha : Away V T x p β h₀) (K : ℕ) :
    let C := 2*T.card*lengthCap h₀ K+6
    Counted V T x p β C ∨
      ∃ u v, p = u++v ∧ Counted V T x u β C ∧ Passage T x u β K := by
  intro C
  obtain ⟨s,t,rfl,hs,hx⟩ := high_prefix ht hp ha
  rcases hx with rfl|hx
  · exact .inl (by simpa using hs.relax (show 2 ≤ C by unfold C;omega))
  rcases low_pass ht hβ hp.last hf.last ha.last hx K with h|⟨u,v,rfl,h₁,h₂⟩
  · exact .inl ((hs.append h).relax (by unfold C;omega))
  exact .inr ⟨_,_,(List.append_assoc ..).symm,(hs.append h₁).relax (by unfold C;omega),
    h₂.prefix hβ.le⟩

theorem Intervals.length (h : Intervals T U x p q α) : q.length = p.length := by
  induction h with
  | block => simp [scaled]
  | append _ _ ih ih' => simp [ih,ih']

theorem normalized (ht : T.Nonempty) (hβ : 0 < β) (hp : Ledger.Paid T x p)
    (hf : Ledger.Floor T x p β) (ha : Away V T x p β h₀) (K : ℕ) :
    let C := 2*T.card*lengthCap h₀ K+6
    ∃ m q F, Counted V T x p β (C*(m+1)) ∧ Intervals T (2*β) x p q F ∧
      travel T q = m*β ∧ 2*K*F ≤ travel T q := by
  intro C
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing x p with
  | _ n ih =>
    rcases next_pass ht hβ hp hf ha K with h|⟨u,v,rfl,hu,hw⟩
    · refine ⟨0,_,_,by simpa using h,Intervals.ignore T p x (by positivity),?_,?_⟩
      · rw [weighted_travel le_rfl];simp
      rw [mul_zero]
      exact travel_nonneg ..
    obtain ⟨q,F,hq,hv,hc⟩ := hw
    have hne : u ≠ [] := by
      intro h
      subst u
      have hh : q = [] := List.length_eq_zero_iff.mp hq.length
      rw [hh,travel_nil] at hv
      exact hβ.ne hv
    have hlen : v.length < (u++v).length := by
      rw [List.length_append]
      exact Nat.lt_add_of_pos_left (List.length_pos_of_ne_nil hne)
    obtain ⟨m,t,E,ht',he,hh,hk⟩ := ih _ (hlen.trans_eq hn) hp.last hf.last ha.last rfl
    refine ⟨m+1,_,_,?_,hq.append he,?_,?_⟩
    · apply (hu.append ht').relax
      dsimp only [C]
      rw [Nat.mul_add _ (m+1) 1,Nat.mul_one,Nat.add_comm]
    · rw [travel_append,hv,hh]
      push_cast
      ring
    rw [travel_append,hv,mul_add]
    exact add_le_add hc hk

theorem low_portions : LowPortions := by
  intro d H K V T x p β ht hβ hp hf ha h
  obtain ⟨m,q,F,hc,hi,he,hs⟩ := normalized ht hβ hp hf ha K
  have hw := h _ _ q (by positivity) hi
  have hm : (m:ℝ)*β ≤ (6*K:ℝ)*β := by linarith only [he,hs,hw]
  have hm' : m ≤ 6*K := by exact_mod_cast le_of_mul_le_mul_right hm hβ
  have hd : T.card ≤ d := by simpa using Finset.card_le_univ T
  exact hc.relax (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)) _)
    (Nat.succ_le_succ hm'))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
