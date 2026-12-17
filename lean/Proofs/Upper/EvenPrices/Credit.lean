import Proofs.Upper.EvenPrices.Threshold

/-! Assemble the two stages that may spend outside credit.
The changes within visits have already been paid internally.
The movement count never enters the bound on the number of
calls made by this step. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}
    {i₀ i₁ i₂ j₀ j₁ j₂ c₀ c₁ : ℕ} {u₀ v₀ : List (Stock d)}
    {g f W W₀ J₀ B₀ U₀ K₀ : ℕ}

namespace Credit

theorem restore (hc : MixAt c) (hu : RepairAt U)
    (hm : Market G A V Z.cone D a b) (hp : AtCuts G A a b p)
    (hpay : Ledger.Paid T x p) (ht : T.Nonempty)
    (hβ : 0 < gap V T x) (hcredit : gap V T x ≤ Z.credit)
    (hl : 1 ≤ (L+1:ℝ)*Z.limit) (hs : 0 < s) (hs' : s ≤ gap V T x)
    (hB : (factor L (exceptions c d D) K:ℝ)*s = gap V T x)
    (he : Economical V T x p s K) (hv : travel Finset.univ p ≤ M*s) :
    let α := s / mixFactor d M (price c (D+1))
    ∃ q, Revision Z V T p q ((1-(1/2:ℝ))*Z.limit*Z.credit) ∧
      AtCuts G A a b q ∧ Ledger.Paid T x q ∧ Counted V T x q α (count U c d D) := by
  intro α
  let ε := (↑(2*K+1):ℝ)*s
  have hε : 0 ≤ ε := mul_nonneg (Nat.cast_nonneg _) hs.le
  obtain ⟨m,bad,⟨hcut,hpaid,hbud,hfix⟩,hn,hlow,hfloor,hcharge,hvar⟩ :=
    hc G A V Z.cone T x p s hm hp hpay hs hv
  have hm' : m.length = p.length := Nat.add_left_cancel (hcut.length.trans hp.length.symm)
  have hα : α ≤ gap V T x := (scale_down hs (mixFactor_pos ..)).2.1.trans hs'
  have hbad : ∀ w ∈ bad, w.first ≤ w.last ∧ w.last ≤ m.length ∧
      travel Finset.univ (segment m w.first w.last) ≤ ε := by
    intro w hw
    have hl' := hlow w hw
    exact ⟨hl'.2.2.1,hl'.2.2.2.1.trans_eq hm'.symm,window_variation hl' hs he hvar⟩
  obtain ⟨q,⟨hq,hqpay,hqb,hqfix⟩,hqcost,hpiece⟩ :=
    hu G A V Z.cone T x m bad α ε hm hcut hpaid ht hβ hα hε hfloor hbad
  refine ⟨q,⟨hbud.trans hqb,V.sub_mem (hm.silent hp) (hm.silent hq),?_,.inr ?_⟩,
    hq,hqpay,Counted.relax hpiece (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) 3)⟩
  · intro i hi
    rw [Pi.sub_apply,hqfix _ hi,hfix _ hi,sub_self]
  exact (residual_compose _ _ m.sum _).trans
    ((add_le_add hcharge (hqcost.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      hε))).trans (pays hβ hcredit hl hB))

theorem optimize (hc : MixAt c) (hu : RepairAt U) (hf : PrepareAt f)
    {w₀ v₀ : ℕ}
    (hg : ∀ d D, d ≤ D → count U c d D ≤ price g D)
    (hv : ∀ d D L, d ≤ L → D ≤ L → ratio f c w₀ d D L ≤ price v₀ L) :
    CreditAt g w₀ v₀ := by
  intro d D L a b P G A H Z T x cs sc hD V hT _ hcs _ hsub hlen hp hz β hβ hcredit hr ht
  have hne : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty,rank_empty] at hT
    omega
  let W := price w₀ L
  let K := (L+1)*price f D
  let B := factor L (exceptions c d D) K
  let M := capacity K W B
  let s := β / B
  let Y := mixFactor d M (price c (D+1))
  have hm := hD.market sc.space hz.cover
  obtain ⟨hs,hs',hB⟩ := scale_down hβ (show 0 < B from factor_pos ..)
  obtain ⟨ha,_,hY⟩ := scale_down hs (show 0 < Y from mixFactor_pos ..)
  obtain ⟨ds,p,hchanges,⟨hcuts,hpay,hbud,_⟩,he⟩ :=
    hf G A V Z.cone T x cs s hm sc.run hD.visits hcs hsub hp hs
  have he' : Economical V T x (moves ds) s K := he.weaken hs.le (Nat.mul_le_mul_right _ hlen)
  have hcap : travel Finset.univ (moves ds) ≤ M*s := total_bound hbud hr ht hs' hβ hB he'
  obtain ⟨q,hrev,hq,hpq,n,hn,hpieces⟩ :=
    restore hc hu hm hcuts hpay hne hβ hcredit hz.size.2.2 hs hs' hB he' hcap
  exact optimized_of_budget hchanges hbud hrev hq hpq hpieces
    ((hn.trans (hg d D hD.dim)).trans (Nat.le_succ _)) ha hr ht
    (ratio_bound hB hY (hv d D L sc.dim hD.size) ha.le)

end Credit

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
