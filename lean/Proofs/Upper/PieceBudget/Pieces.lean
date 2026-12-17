import Statements.PieceBudget
import Proofs.Upper.GreedyPieces.Theorem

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
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
variable [Fintype J]

omit [Fintype J] in
theorem Margin.promote (h : Margin A m C B L₀) (hd : LowerDepth d I J K O A C U.card k₀ (U \ P).card)
    (hx : Runs X G s U A 1) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀)
    (he : (G.roots s (U \ P)).Nonempty) : Budget X G s U A.precision B (L₀^3) := by
  obtain ⟨i,hi⟩ := he
  obtain ⟨hu,hw⟩ := Layout.mem_roots.mp hi
  have hv : (U \ G.roots s U).card < (U \ P).card := by
    refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl hp,fun h' => ?_⟩
    exact (mem_sdiff.mp (h' hu)).2 (Layout.mem_roots.mpr ⟨(mem_sdiff.mp hu).1,hw⟩)
  have hc := hd rfl hx hn Subset.rfl (hne.mono hp) hk hv
  exact Budget.weak hc (hx.bill_nonneg _) h.pos h.budget (h.c_le.trans (h.lpow (by decide)))

theorem Margin.allowed (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hi : Through d I J K O A C (U.card-1))
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hd : LowerDepth d I J K O A C U.card k₀ (U \ P).card)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀) (hφ : Gauge X G s U P L₀ φ)
    (hr : r.inside s) (hg : r.good) (he : Allowed X G U P C φ r) :
    Budget X (G.reset P (X.height r P)) r U A.precision B (L₀^3) := by
  have hp' := hp.trans (Layout.roots_inside hr)
  have hy := (hx.sub hr hg).reset hp'
  have hn' : (G.reset P (X.height r P)).Nested r U := hn.sub hr Subset.rfl
  rcases he with he|he
  · exact h.slow hrd hs hi hl hx hp hk hφ hr hy hn' (Layout.Refines.refl G r U) hp' he
  exact h.promote hd hy hn' hp' hne (hk.sub hr) he

theorem Margin.pieces (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hi : Through d I J K O A C (U.card-1))
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hd : LowerDepth d I J K O A C U.card k₀ (U \ P).card)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀) (hφ : Gauge X G s U P L₀ φ) :
    ∃ Λ N, Pieces X G s U P A m C B L₀ φ Λ N := by
  obtain ⟨Λ,N,ho⟩ := greedy X G U C hx.good hne
    (fun _ ht => h.lpos.le.trans (hφ.lower _ ht))
  exact ⟨Λ,N,h,hx,hn,hp,hne,hφ,ho,fun _ hj _ hr hg =>
    h.allowed hrd hs hi hl hd hx hn hp hne hk hφ (hr.trans (ho.piece hj)) hg
      ((ho.each _ hj).sub hr)⟩

end VASS.Ordinary.Travel.Pricing
