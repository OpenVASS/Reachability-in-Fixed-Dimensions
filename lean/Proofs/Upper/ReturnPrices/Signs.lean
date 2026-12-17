import Proofs.Upper.ReturnPrices.Reading

namespace VASS.Ordinary.Raw.Terminal

open Matrix Linear.Timeline Travel.Pricing Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}
variable {H M : ℕ} {base : Fin n → Config d}
variable {Y : ℕ} {b₀ : Arc d} {u₀ w₁ : List (Arc d)}
    {ρ : Quote T (Fee d P)}

noncomputable def signRows (v : Stock d) : Fin d ⊕ Fin d → Arc d → ℤ :=
  Sum.elim (fun i => if 0 ≤ v i then (fun e => e.change i) else (fun _ => 0))
    (fun i => if v i ≤ 0 then (fun e => -e.change i) else (fun _ => 0))

noncomputable def Positions.query (S : Positions d n P) (l : Fin n) (w : List (Arc d)) :
    Query d (Fin d ⊕ Fin d) where
  graph := S.graph
  guard := S.guard
  base := S.base l
  word := w
  test := signRows (S.old l)

theorem signRows_iff (v : Stock d) (w : List (Arc d)) :
    (∀ j, 0 ≤ reading (signRows v j) w) ↔ SameSigns v (liftRow (effect w)) := by
  constructor
  · intro h i
    simp only [liftRow]
    constructor
    · intro hi
      have hu := h (.inl i)
      simp [signRows,hi] at hu
      exact_mod_cast hu
    intro hi
    have hu := h (.inr i)
    simp [signRows,hi] at hu
    exact_mod_cast hu
  rintro h (i|i)
  · by_cases hi : 0 ≤ v i
    · have hu : 0 ≤ (effect w i : ℝ) := (h i).1 hi
      simp [signRows,hi]
      exact_mod_cast hu
    simp [signRows,hi]
  by_cases hi : v i ≤ 0
  · have hu : (effect w i : ℝ) ≤ 0 := (h i).2 hi
    simp [signRows,hi]
    exact_mod_cast hu
  simp [signRows,hi]

theorem accepts_iff : (S.query l w₁).accepts u₀ ↔ S.accepts l u₀ := by
  simp only [Query.accepts,Positions.query,Positions.accepts,signRows_iff]

theorem query_ready (hh : S.graph.length ≤ L) (hg : BoundUpdates S.graph L)
    (hl : L ≤ M) (ha : S.accepts l w₁) : (S.query l w₁).Ready M := by
  refine ⟨hh.trans hl,fun e he i => (hg _ he i).trans hl,?_,accepts_iff.mpr ha⟩
  rintro (i|i) e he <;> simp only [Positions.query,signRows,Sum.elim_inl,Sum.elim_inr] <;>
    split <;> simp [(hg e he i).trans hl]

end Retain
end VASS.Ordinary.Raw.Terminal
