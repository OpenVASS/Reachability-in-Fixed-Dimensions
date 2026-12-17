import Proofs.Upper.IntervalPrices.High

/-! Absorb the signed total into the endpoint and distance
terms. Charge only the current tests on the left hand side. -/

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

theorem absorb_signed (hp : Priced O T x p β C)
    (h : ∀ M F q, Intervals T M x p q F →
      travel (O \ T) [q.sum] ≤ K * (F+β)) :
    OneMaximum T x p β (C*(K+1)) := by
  intro M F q hM hw
  apply (hp M F q hM hw).trans
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hM
  linarith only [h M F q hw,hh]

theorem portion_cost (u c e : ℕ) :
    ∃ v, ∀ d D, d ≤ D →
      pieceCap d (2*(elementary u (d+D)+2)) (price c D*(price e D+1)) ≤ price v D := by
  let I := {p : ℕ × ℕ // p.1 ≤ p.2}
  let X (p : I) := p.val.2
  have h := RR.start X
  have hd : Within (RR.family X) (fun p => p.val.1) := h.lower fun p => p.property
  have hH := (Within.const 2).mul (((hd.add h).elementary u).add (.const 2))
  have hK := (RR.nested h c).mul ((RR.nested h e).add (.const 1))
  have hD := (((Within.const 4).mul (hK.add (.const 1))).mul hH).add (.const 1)
  obtain ⟨v,hv⟩ := ((((Within.const 2).mul hd).mul hD).add (.const 6)).mul
    (((Within.const 6).mul hK).add (.const 1))
  exact ⟨v,fun d D hd => hv ⟨(d,D),hd⟩⟩

theorem priced_portions : PricedPortions := by
  rintro ⟨c,hc⟩
  obtain ⟨u,hu⟩ := high_cuts
  obtain ⟨e,he⟩ := weighted_totals
  obtain ⟨v,hv⟩ := portion_cost u c e
  refine ⟨v,?_,?_⟩
  · intro d P D a b G A V I T x p hm ht hcuts hp β hβ
    obtain ⟨q,hi,hprice,_⟩ := hc G A V I T T x p β hm (Finset.Subset.refl _) hcuts hp hβ
    refine ⟨q,hi,?_⟩
    have haway := hu G A V I T x q hm hi.1 hi.2.1
    have hf := gap_floor hi.2.1 (fun _ hz => (hm.movements hi.1 _ hz).1)
    have hmax := absorb_signed (K := price e D) hprice (by
      intro M F m hh
      have hF := (travel_nonneg ..).trans (hh.displacement hi.2.1)
      rw [Finset.sdiff_self,zero_single (fun _ h => (Finset.notMem_empty _ h).elim)]
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hF hβ.le))
    obtain ⟨n,hn,hp⟩ := low_portions V T x q β ht hβ hi.2.1 hf haway hmax
    exact ⟨n,hn.trans (hv d D hm.dim),hp⟩
  intro d P D L a b G A H Z T x p V hm hg hP hcom ht hcuts hp hz β hβ
  have hpos := hz.credit.trans_lt hβ
  obtain ⟨q,hi,hprice,_⟩ := hc G A V Z.cone Z.older T x p β hm hz.subset hcuts hp hpos
  refine ⟨q,hi,?_⟩
  have haway := hu G A V Z.cone T x q hm hi.1 hi.2.1
  have hf := gap_floor hi.2.1 (fun _ hz => (hm.movements hi.1 _ hz).1)
  have hmax := absorb_signed (K := price e D) hprice (by
    intro M F m hh
    have h₁ := he G A H Z T x p q m M F hg hm.dim hP hm.width hcom hi.1 hz hβ
      hi.2.2.1 hi.2.1 hh
    exact (mass_mono Finset.sdiff_subset (fun _ _ => expense_nonneg _ _)).trans h₁.2.2)
  obtain ⟨n,hn,hp⟩ := low_portions V T x q β ht hpos hi.2.1 hf haway hmax
  exact ⟨n,hn.trans (hv d D hm.dim),hp⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
