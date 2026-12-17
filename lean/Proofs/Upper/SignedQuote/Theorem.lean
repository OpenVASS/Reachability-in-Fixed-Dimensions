import Proofs.Upper.SignedQuote.Tests

/-! The adjusted quote jumps only when little stock is
present. Each jump of the physical rates uses a jump of that
quote on the corresponding tested stock. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping

variable {d n P D a b L h k B M : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s : ℝ} {i : Fin d} {l : Fin n}
    {K H : Type} [Fintype K] [Fintype H]
    {t : K → Fin n} {w : K → List (Arc d)} {μ ν : K → ℝ}
    {e : K → Timeline.Step n (Fin d) (Charges d P)}
    {f : Fin n → Stock d} {u : List (Arc d)} {Q : Quote (Fin d) (Charges d P)}
open Travel.Pricing
variable {C : Pricing.Query (d+1) (Tests d P)} {r : ℕ} {y₀ : List (Arc (d+1))}
    {N : ℕ} {b₀ : ℝ} {Z : K → Pricing.Query (d+1) (Tests d P)}
    {σ : K → ℝ} {p₀ : ℕ → Stock d}

theorem stock_at_jump (hp : Plan (problem S D O T x) e μ)
    (hj : Q.jumps (problem S D O T x) e μ ≤ δ)
    (hh : h+1 < n) (hi : Q.rate (h+1) i < Q.rate h i) :
    (problem S D O T x).stock e μ (h+1) i ≤ δ := by
  let A := problem S D O T x
  let g (j : Fin (n+1)) (i : Fin d) :=
    if 0 < j.val ∧ j.val < n ∧ Q.rate j i < Q.rate (j.val-1) i then A.stock e μ j i else 0
  have hg (j : Fin (n+1)) (i : Fin d) : 0 ≤ g j i := by
    unfold g
    split
    · have h₀ : A.need j = 0 := by simp [A,problem,Job.need]
      simpa only [h₀,Pi.zero_apply] using
        (show A.need j i ≤ A.stock e μ j i from hp.paid j (Nat.le_of_lt_succ j.isLt) i)
    exact le_rfl
  let j : Fin (n+1) := ⟨h+1,hh.trans (Nat.lt_succ_self _)⟩
  have h₁ : g j i ≤ ∑ u, g j u := Finset.single_le_sum
    (fun u _ => hg j u) (Finset.mem_univ _)
  have h₂ : (∑ u, g j u) ≤ ∑ k, ∑ u, g k u := Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg (fun u _ => hg k u)) (Finset.mem_univ _)
  have he : g j i = A.stock e μ (h+1) i := by simp [j,g,hh,hi]
  rw [he] at h₁
  exact (h₁.trans h₂).trans hj

theorem prices_at (hb : 0 < b₀) (hp : Plan (problem S D O T x) e μ)
    (hr : Realizes S D O T x e μ t w f)
    (hj : Q.jumps (problem S D O T x) e μ ≤ δ) :
    PricesAt T x f (rates Q T b₀) δ := by
  refine ⟨rates_increasing Q T hb,fun t i hi => rates_outside Q _ hi _,?_⟩
  intro h hh i hi hne
  have hlt : Q.rate (h+1) i < Q.rate h i := by
    apply lt_of_le_of_ne (Q.decreasing (Nat.le_succ _) _)
    intro he
    apply hne
    simp only [rates,raw,mask_at,if_pos hi,he]
  have h := stock_at_jump hp hj hh hlt
  rwa [hr.stock,mask_at,if_pos hi] at h

theorem signed_quote : SignedQuote := by
  intro d n P D L N K _ S O T x t w μ f C B δ v A ht hb hp hr hc hq
  obtain ⟨H,fi,e,he,hen⟩ := options S O T x D N t w
  obtain ⟨Q,hbound,hjump,hw⟩ := hq e he
  refine ⟨rates Q T B,fun k => offset Q S B (w k),prices_at hb hp hr hjump,
    fun k => test_ready ht hb (hc k) ?_,fun _ hν hle => quoted_cost ht hb hc hw hν hle⟩
  intro u hu hl
  obtain ⟨j,hj⟩ := hen k u hu hl
  have h := hbound j
  rw [hj] at h
  exact h

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
