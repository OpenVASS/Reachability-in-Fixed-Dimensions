import Statements.PriceSchedules
import Proofs.Upper.SignedQuote.Theorem

/-! First minimize with the signed constraints. Then bound the
finite list and enlarge by all substitutes up to the prescribed
power of that bound. No uniform size bound on the plan is used. -/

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

theorem tolerance (n : ℕ) (hs : 0 < s) (hb : 1 ≤ b₀) :
    ∃ δ : ℝ, 0 < δ ∧ b₀*((n:ℝ)+1)*δ ≤ 1 ∧ δ^2 ≤ s ∧ ((n:ℝ)+1)*δ ≤ s := by
  have hn : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hc : 1 ≤ b₀*((n:ℝ)+1) := one_le_mul_of_one_le_of_one_le hb hn
  let δ := min (1/(b₀*((n:ℝ)+1))) (s/((n:ℝ)+1))
  have h₀ : 0 < δ := lt_min (one_div_pos.mpr (zero_lt_one.trans_le hc))
    (div_pos hs (zero_lt_one.trans_le hn))
  have h₁ : b₀*((n:ℝ)+1)*δ ≤ 1 := (le_div_iff₀' (zero_lt_one.trans_le hc)).mp (min_le_left ..)
  have h₂ : ((n:ℝ)+1)*δ ≤ s := (le_div_iff₀' (zero_lt_one.trans_le hn)).mp (min_le_right ..)
  have h₃ := (le_mul_of_one_le_left h₀.le hc).trans h₁
  refine ⟨δ,h₀,h₁,?_,h₂⟩
  rw [sq]
  exact (mul_le_of_le_one_left h₀.le h₃).trans ((le_mul_of_one_le_left h₀.le hn).trans h₂)

theorem schedules (hc : ∀ {n : ℕ} (S : Positions d n P) (O : Finset (Fin d))
    (l : Fin n) (u : List (Arc d)), S.Valid → BoundUpdates S.graph D → allowed S D l u →
      ∃ C, Coded S D L O l u C) : SchedulesAt d P D L := by
  intro n S O T x s power ht hv hg hshort hp hs
  let B : ℝ := coefficient d P D
  have hB : 1 ≤ B := by unfold B; exact_mod_cast coefficient_pos d P D
  obtain ⟨δ,hδ,hsmall,herror,hj⟩ := tolerance n hs hB
  obtain ⟨hbound,hsol,hreal⟩ := signed_job S O T x hv hg hshort hp
  obtain ⟨K,fi,e,μ,hplan,hq⟩ :=
    weighted_filter (problem S D O T x) B δ hB hδ hsmall hbound hsol
  obtain ⟨t,w,f,hr⟩ := hreal e μ hplan
  choose C hC using fun k => hc S O (t k) (w k) hv hg (hr.legal k)
  obtain ⟨m,hm⟩ := FL.size_witness C
  have het := hr.options
  subst e
  obtain ⟨p,σ,hp',htest,hgain⟩ := signed_quote (N := power m) S O T x t w μ f C B δ ht
    (zero_lt_one.trans_le hB) hplan hr hC hq
  exact ⟨K,fi,⟨⟨t,w,μ,f,p,σ,C,m,δ,hδ,herror,hj,hplan.nonneg,hr,hp',hC,hm,htest,hgain⟩⟩⟩

theorem price_schedules : PriceSchedules := by
  obtain ⟨c,hc⟩ := signed_substitutes
  refine ⟨c,?_⟩
  intro d P D hd hp
  obtain ⟨L,hl,hL,h₁,h₂,h⟩ := hc d P D hd hp
  exact ⟨L,hl,hL,h₁,h₂,schedules h⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
