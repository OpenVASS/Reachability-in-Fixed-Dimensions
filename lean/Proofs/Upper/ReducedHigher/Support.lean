import Statements.ReducedHigher
import Proofs.Upper.KernelSupport.Lift
import Proofs.Upper.KernelRoom.Price
import Proofs.Upper.RankDefect.Chunk

/-! Discharge every case with a planar selection or a crossing on
some supporting graph, using its actual cycle span. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

open Scales

theorem support_selection :
    ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (J : Finset (Fin d))
      (A : Chunk d) (n L r s h U : ℕ),
      2 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → A.Good G s h U →
      ¬Resistant G J A L r s h → Priced G J A n L r s h U c g := by
  obtain ⟨a,ha⟩ := pick
  obtain ⟨u,hu⟩ := cross_at
  obtain ⟨g,hg⟩ := StockPath.contactBound (elementary_start (id : ℕ → ℕ))
  refine ⟨a+u,g,?_⟩
  intro d G J A n L r s h U hr hd hd' hl hv hc he
  by_cases low : ∃ K, Reads G A K ∧
      (Compressible (silentSpace (cycleSpace K) A.waiting) (J \ A.waiting) ∨
        dimension (silentSpace (cycleSpace K) A.waiting) ≤ 2)
  · obtain ⟨K,hK,here⟩ := low
    apply hK.priced hc.nonempty
    have h₀ : StockPath.contactCost d ≤ elementary g n+1 :=
      ((hg d).trans (elementary_mono _ hd)).trans (Nat.le_add_right ..)
    have hp : Priced K J A n L r s h U a g := by
      apply Priced.of_request h₀
      intro R p q hR h₁ h₂
      subst s h
      exact ha K (cycleSpace K) J A L U R p q r _ hd' (hK.2.2.trans hl)
        (fun _ h => hv _ (hK.1 h)) (fun _ _ h => closed_space h) (hK.good hc)
        hr (Nat.succ_pos _) (.inl here) hR
    exact hp.relax (Nat.le_add_right ..) le_rfl
  have bad : ¬∀ K, Reads G A K → ¬Crosses K (cycleSpace K) A r (s+L) h := by
    intro hcut
    apply he
    refine ⟨fun K hK hx => low ⟨K,hK,.inl hx⟩,?_,hcut⟩
    intro K hK
    by_contra! hb
    exact low ⟨K,hK,.inr (by omega)⟩
  push Not at bad
  obtain ⟨K,hK,hcut⟩ := bad
  have hp := hu K (cycleSpace K) J A L s h U r 1 hd' (hK.2.2.trans hl)
    (fun _ h => hv _ (hK.1 h)) le_rfl (hK.good hc) hr le_rfl hcut
  apply hK.priced hc.nonempty
  exact (Priced.endpoint (Nat.succ_pos _) hp).relax (Nat.le_add_left ..) le_rfl

end VASS.Ordinary.Raw.Terminal.Outer
