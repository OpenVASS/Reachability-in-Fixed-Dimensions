import Statements.CommonPrices
import Proofs.Upper.JointPrices.Theorem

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

theorem split (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Joint.rounds A.width+n+1) A)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (ho : G.fixed s P (fun t => (X t).price)) (hg : X.cost s ≤ 0) :
    let C := Joint.bound m A.width
    let f := X.charge G s U (U \ P) A.precision
    (-X.cost s) ≤ C^5*f ∨
      ∃ S F H,
        Rounds d (Fintype.card I) (Fintype.card J) m (Joint.rounds A.width+n) (A.next S) ∧
        Runs (X.refine F) H s U (A.next S) 1 ∧ H.Nested s U ∧ P ⊆ H.roots s U ∧
        H.fixed s P (fun t => (X t).price) ∧
        (X.refine F).charge H s U (U \ P) A.precision ≤ C^11*f ∧
        (X.refine F).rank H s U P s.lo < X.rank G s U P s.lo := by
  let C := Joint.bound m A.width
  let f := X.charge G s U (U \ P) A.precision
  have hr := hrd.take (show Joint.rounds A.width ≤ Joint.rounds A.width+n+1 by omega)
  have h : Limits A m C := Joint.limits hr
  have hc := h.pos
  have hp' := hp.trans (G.roots_sub s U)
  have hl : Through d I J K O A C (U \ P).card :=
    fun he => (joint_prices A m hr).1 (he.trans ((card_le_card sdiff_subset).trans hx.card.le))
  obtain ⟨φ,hφ⟩ := price_gauge X G s U P (C^2) (by positivity)
  have ht := hx.good.lo_mem
  have he := hφ.lower s.lo ht
  have hd := h.step_ratio he
  have hd' := zero_lt_one.trans_le hd.1
  obtain ⟨hloss,H,hh,hn',hp₁,hb⟩ := h.constant_site hl hx hn hp hd' hd.2.1 hd.2.2.1
    ((one_le_pow₀ h.one).trans he) ht (ho.calm.mono hd'.le) (hφ.near _ ht) ho
  rcases he.eq_or_lt with he|he
  · left
    rw [← he,← pow_add] at hloss
    exact hloss
  have ho' := ho.refines (hh.refines.sub (inside.refl s) hp')
  have hf : H.fixed s (U \ (U \ P)) (fun t => (X t).price) := by
    rw [sdiff_sdiff_eq_self hp']
    exact ho'
  obtain ⟨S,F,hr',hy,hy',hk⟩ := price_rounds X G H s s U (U \ P) A _ m 1 _ hrd hx
    (inside.refl s) hx.good hh hn' sdiff_subset hf zero_le_one hd.1 hd'
  refine Or.inr ⟨S,F,H,hr',hy.runs,hn',hp₁,ho',?_,(hk s.lo ht P hp').2
    (fun ha => hφ.far _ ht he (ha.mono Subset.rfl hd.2.2.2))⟩
  rw [max_eq_right hg,zero_div,add_zero] at hb
  rw [max_eq_right hg,mul_zero,zero_div,add_zero] at hy'
  exact hy'.trans ((mul_le_mul h.room hb ((hh.runs hx).charge_nonneg sdiff_subset _)
    hc.le).trans_eq (by change C * (C^10*f) = C^11*f; ring))

end Common

end VASS.Ordinary.Travel.Pricing
