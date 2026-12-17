import Proofs.Upper.SignedQuote.Rates
import Proofs.Upper.Graph.Catalogue

/-! Take the finite family of all short legal alternatives
before the quote is chosen. The encoded substitute has enough
fee inventory and enough length for its decoded return. -/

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

theorem options (S : Positions d n P) (O T : Finset (Fin d)) (x : Stock d)
    (D N : ℕ) (t : K → Fin n) (w : K → List (Arc d)) :
    ∃ (H : Type) (_ : Fintype H) (e : H → Timeline.Step n (Fin d) (Charges d P)),
      (∀ j, (problem S D O T x).legal (e j)) ∧
      ∀ k u, allowed S D (t k) u → u.length ≤ N * (w k).length →
        ∃ j, e j = option S O T (t k) u := by
  classical
  let W k := (words S.graph (N*(w k).length)).toFinset.filter (allowed S D (t k))
  let H := Σ k, ↥(W k)
  refine ⟨H,inferInstance,fun j => option S O T (t j.1) j.2.val,?_,?_⟩
  · intro j
    exact ⟨_,(Finset.mem_filter.mp j.2.property).2,rfl⟩
  intro k u hu hl
  have h : u ∈ W k := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (words_mem _ _ _ (accepted hu).1.trace.subset hl),hu⟩
  exact ⟨⟨k,u,h⟩,rfl⟩

theorem test_ready (ht : T ⊆ O) (hb : 0 < b₀) (hc : Coded S D L O l u C)
    (hp : ∀ v, allowed S D l v → v.length ≤ N*u.length →
      Q.profit (option S O T l v) ≤ 2*b₀*v.length) :
    (pricedTerm O C (rates Q T b₀ l) (offset Q S b₀ u)).Ready L N 1 := by
  refine ⟨hc.ready,hc.limited,?_⟩
  intro r _ hr y hy
  obtain ⟨v,hv,hlen,hvy,hread,hfees⟩ := hc.substitute _ y hy
  have h₁ := hp v hv (hlen.trans (Nat.mul_le_mul_right _ hr))
  have h₂ := pair_value ht hb Q S l v
  have hB : 0 < 2*b₀ := by positivity
  have h₃ : offset Q S b₀ v ≤ r * offset Q S b₀ u := by
    unfold offset
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (FL.offset_le
      (show 0 ≤ feeRates Q from fun j => zero_le_one.trans (Q.fee_high _)) hfees) hB.le
  have h₄ : 0 ≤ rates Q T b₀ l ⬝ᵥ mask O (liftRow (effect v)) + offset Q S b₀ v + v.length := by
    apply le_of_mul_le_mul_left _ hB
    rw [mul_zero,mul_add,h₂]
    linarith only [h₁]
  change 0 ≤ reserve (axes O) (rates Q T b₀ l) (offset Q S b₀ u) 1 r y
  rw [reserve,value,hread,one_mul]
  exact h₄.trans (add_le_add (add_le_add le_rfl h₃) (Nat.cast_le.mpr hvy))

theorem quoted_cost (ht : T ⊆ O) (hb : 0 < b₀)
    (hc : ∀ k, Coded S D L O (t k) (w k) (Z k))
    (hw : Q.Weighted (fun k => option S O T (t k) (w k)) μ b₀ δ)
    (hν : 0 ≤ ν) (hle : ν ≤ μ) :
    let terms := fun k => pricedTerm O (Z k) (rates Q T b₀ (t k)) (offset Q S b₀ (w k))
    3/8 * (∑ k, ν k * (w k).length) ≤ -(ν ⬝ᵥ Shorten.costs terms) + δ^2 := by
  intro terms
  have he (k) : 2*b₀ * Shorten.costs terms k = -Q.profit (option S O T (t k) (w k)) := by
    simp only [Shorten.costs,terms,pricedTerm,Term.gain,value,Nat.cast_one,one_mul,(hc k).change]
    exact pair_value ht hb Q S _ _
  have he' : 2*b₀ * (ν ⬝ᵥ Shorten.costs terms) =
      -∑ k, ν k * Q.profit (option S O T (t k) (w k)) := by
    rw [dotProduct,Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm,he k,mul_neg]
  have h := hw ν hν hle
  change 3*b₀/4 * (∑ k, ν k * (w k).length) ≤ _ at h
  apply le_of_mul_le_mul_left _ hb
  linarith only [h,he',mul_nonneg hb.le (sq_nonneg δ)]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
