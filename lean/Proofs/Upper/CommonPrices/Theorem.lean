import Proofs.Upper.CommonPrices.Step

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {l n₀ j₀ : ℕ}

namespace Common

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem negative (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Joint.rounds A.width+n) A)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (ho : G.fixed s P (fun t => (X t).price)) (hg : X.cost s ≤ 0)
    (hi : X.rank G s U P s.lo < n) :
    -X.cost s ≤ (Joint.bound m A.width)^(11*n) * X.charge G s U (U \ P) A.precision := by
  induction n generalizing X G A with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    let C := Joint.bound m A.width
    let f := X.charge G s U (U \ P) A.precision
    have h : Limits A m C := Joint.limits
      (hrd.take (show Joint.rounds A.width ≤ Joint.rounds A.width+(n+1) by omega))
    rcases split hrd hx hn hp ho hg with he|⟨S,F,H,hr,hy,hn',hp',ho',hb,he⟩
    · exact he.trans (mul_le_mul_of_nonneg_right (h.pow (by omega)) (hx.charge_nonneg sdiff_subset _))
    have h' := ih (A:=A.next S) (X:=X.refine F) hr hy hn' hp' ho' hg
      (he.trans_le (Nat.le_of_lt_succ hi))
    refine h'.trans ((mul_le_mul_of_nonneg_left hb (pow_nonneg h.pos.le (11*n))).trans_eq ?_)
    change C^(11*n) * (C^11 * f) = C^(11*(n+1))*f
    rw [← mul_assoc,← pow_add,Nat.mul_succ]

omit [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O] in
theorem count (p : ℕ) : rounds p ≤ 8*(p+2)^4 := by
  unfold rounds Joint.rounds Joint.steps Joint.block Loss.steps
  nlinarith [Nat.zero_le (p^2),Nat.zero_le (p^3),Nat.zero_le (p^4)]

end Common

theorem common_prices : CommonPrices := by
  intro d I J K O _ _ _ _ _ X G s U P A m hrd hx hn hp ho
  have he : X.net G s P = ∑ i ∈ P, |s.total fun t => (X t).change i| := by
    refine sum_congr rfl fun i hi => ?_
    rw [hx.good.parts_single (Layout.mem_roots.mp (hp hi)).2,sum_singleton]
  have hf := hx.charge_nonneg (sdiff_subset (s:=U) (t:=P)) A.precision
  have hr := hrd.take (Nat.le_add_right (Joint.rounds A.width) (A.width+1))
  have hc : 0 ≤ Common.bound m A.width := pow_nonneg (Joint.limits hr).pos.le _
  have hb : max (-X.cost s) 0 ≤ Common.bound m A.width *
      X.charge G s U (U \ P) A.precision := by
    refine max_le ?_ (mul_nonneg hc hf)
    rcases le_total (X.cost s) 0 with hg|hg
    · exact Common.negative (n:=A.width+1) hrd hx hn hp ho hg
        (Nat.lt_succ_of_le (Loss.rank_bound hx P))
    exact (neg_nonpos.mpr hg).trans (mul_nonneg hc hf)
  rw [Track.charge,sdiff_sdiff_eq_self (hp.trans (G.roots_sub s U)),he] at hb
  exact hb

end VASS.Ordinary.Travel.Pricing
