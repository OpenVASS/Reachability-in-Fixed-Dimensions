import Statements.SignedPool
import Proofs.Upper.PaidSections.Account
import Proofs.Upper.PlanarTests.Transfer
import Proofs.Upper.LowFace.Direction

/-! The zero threshold grants a permitted realization of every letter
element. This places each assigned residual in the silent space, even
before the higher threshold used for the pooled word is reached. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P n K E B a b j k l : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {x y z : Stock d} {p q r t f g w m u : List (Stock d)}
    {C : Visit d P} {cs ds es fs us vs : List (Visit d P)} {α s : ℝ}
    {Ω : Finset (Letter d P)}


open Redemption Linear.Grouping

variable {H : Space d}

theorem zero_raised (G : List (Arc d)) (A : Chunk d) (k : ℕ) : AllRaised G A 0 k := by
  intro i _
  exact .peak ⟨[],_,rfl,by simp [marking]⟩

theorem assigned_silent (hg : cycleSpace G ≤ H) (hc : Visits G A a b cs)
    (ha : Assigned Visit.letter Letter.generates cs r) :
    ∀ v ∈ r, v ∈ silentSpace H A.waiting := by
  induction hc generalizing r with
  | nil =>
    cases ha
    simp
  | cons h _ ih =>
    cases ha with
    | cons hv ht =>
      intro v he
      rcases List.mem_cons.mp he with rfl|he
      · obtain ⟨Y,hY,rfl⟩ := h.pool 0 (zero_raised G A _) _ hv
        exact silent_site hg hY
      exact ih ht _ he

theorem PaidBlock.signs (h : PaidBlock G A T R D a b x cs us es vs fs m t r)
    (hc : Visits G A a k (cs++us++es)) (hg : cycleSpace G ≤ H)
    (hd : D ⊆ R) (hr : R ⊆ T)
    (he : rankOn (silentSpace H A.waiting) D = rankOn (silentSpace H A.waiting) R)
    (hk : rankOn (silentSpace H A.waiting) R + 1 = rankOn (silentSpace H A.waiting) T)
    (hy : y ∈ silentSpace (silentSpace H A.waiting) R)
    (hp : ∀ i ∈ T \ R, 0 < y i) : Ledger.OneSided T r := by
  intro v hv
  have hs := assigned_silent hg hc h.large v hv
  have hv' := determines_iff.mp ((rank_iff hd).mp he)
    (show v ∈ silentSpace (silentSpace H A.waiting) D from ⟨hs,h.silent _ hv⟩)
  obtain ⟨α,hα⟩ := side_line hr hk hy hp hv'
  have hn (i) (hi : i ∈ T) : 0 ≤ y i := by
    by_cases h : i ∈ R
    · exact (hy.2 i h).ge
    exact (hp i (Finset.mem_sdiff.mpr ⟨hi,h⟩)).le
  rcases le_total 0 α with hh|hh
  · exact .inl (fun i hi => (mul_nonneg hh (hn i hi)).trans_eq (hα i hi).symm)
  exact .inr (fun i hi => (hα i hi).trans_le (mul_nonpos_of_nonpos_of_nonneg hh (hn i hi)))

end VASS.Ordinary.Raw.Terminal.Retain
