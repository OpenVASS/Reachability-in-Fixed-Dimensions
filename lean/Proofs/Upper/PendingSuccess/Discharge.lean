import Proofs.Upper.PendingSuccess.Stock

/-! Place the returned movement at the first pool of the tail.
Both components of the prefix, including all their private sites,
finish by the entrance to that pool. -/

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

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}
variable {Λ : Finset (Fee d B)} {X' : ℕ} {es' : List (Visit d P)}
variable {vs us fs gs : List (Visit d P)} {k₀ e₀ K₁ K₂ E₁ E₂ E₃ : ℕ}
    {m₁ m₂ u₁ u₂ v₁ v₂ : List (Stock d)} {Ω : Finset (Letter d P)}
variable {bs : List (Visit d P)} {r₀ z₁ z₂ : Stock d}
    {m₀ p₀ q₀ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {r₃ B₀ s₀ M₀ U₁ K₃ A₀ : ℝ} {Z₀ : Reservation d}

namespace Plain

variable {debt : Sponsor d P} {funds : List (Sponsor d P)} {y₁ y₂ : Stock d}
variable {zs ys ts as' bs' : List (Site d)} {Y₀ Y₁ : Site d}

theorem discharge (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hσ : 1/2 ≤ σ) (hβ : 0 ≤ β)
    (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (ht : ParallelTail V T (Z.part α) x cs fs debt.visit ds β)
    (he : Preserves (moves fs) p)
    (hq : Pending (Z.part ε) V T (debt::funds) δ (σ • x) (scaled σ (moves cs)) q)
    (hw : Preserves (scaled β p ++ q) w)
    (hp : Ledger.Paid T ((β+σ) • x + δ • buffer funds) w) :
    ∃ u, Assigned Visit.letter Letter.generates (debt.visit::ds) u ∧
      Pending (Z.part (α+ε)) V T funds δ ((β+σ) • x)
        (scaled (β+σ) (moves (cs++debt.visit::ds))) (w++u) := by
  obtain ⟨l,hl,hq⟩ := hq.settle
  cases hl with
  | @cons b y _ v hy hv =>
    rw [deposits_cons,append_scaled] at hq
    obtain ⟨u,hu,hs,hpay⟩ := ht σ δ y hσ hδ (hδ'.trans hσ) hy.1
    refine ⟨_,hu,hp.append (hpay _ (fun _ hi => hp.finish hi)
        (opening_le hv he hw hq)),v,hv,?_⟩
    exact settle_success hα hε hβ hδ (hδ'.trans hσ) he hw hs hq

theorem PendingService.success
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hσ : 1/2 ≤ σ) (hβ : 0 ≤ β)
    (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hi : ∀ i ∈ R, debt.cap i = 0) (ho : ∀ i ∈ T \ R, debt.cap i ≤ β*M₀)
    (hM : P+visitCap d P P ≤ M)
    (hv : Visits G A debt.visit.first (b+1) (debt.visit::ds))
    (ht : AllRaised G A h debt.visit.last)
    (hp : Protection G A V (Z.part α) T R a debt.visit.first x cs fs debt.visit ds β M₀)
    (hs : Service G A R x a debt.visit.first M h k (moves fs))
    (hq : PendingService G A (Z.part ε) V T (debt::funds) δ (σ • x) a debt.visit.first
      (scaled σ (moves cs)) M h n) :
    PendingService G A (Z.part (α+ε)) V T funds δ ((β+σ) • x) a b
      (scaled (β+σ) (moves (cs++debt.visit::ds))) M h (k+n+(debt.visit::ds).length) := by
  obtain ⟨ys,hy,hy',he,hpay⟩ := hs
  obtain ⟨zs,hz,hz',hq⟩ := hq
  obtain ⟨ws,hw,hl,hw',hpaid⟩ := merge_peaks G A ys zs β hy hz hβ
  have hw₀ := merged_paid (protection_paid hp hδ' hβ hi ho he hpay) hq.paid hpaid
  obtain ⟨u,hu,hu'⟩ := discharge hδ hδ' hσ hβ hα hε hp.tail he hq (perm_preserves hw') hw₀
  obtain ⟨ts,hts,hts'⟩ := visit_pools G A h _ _ _ hv ht u hu
  refine ⟨ws++ts,hw.append (hts.relax hM le_rfl),?_,by rw [List.map_append,hts'];exact hu'⟩
  rw [List.length_append,hl,← List.length_map (as := ts) (f := Site.move),hts',
    ← List.Forall₂.length_eq hu]
  exact Nat.add_le_add_right (Nat.add_le_add hy' hz') _

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
