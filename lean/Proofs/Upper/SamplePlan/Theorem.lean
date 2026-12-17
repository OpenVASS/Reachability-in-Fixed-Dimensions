import Proofs.Upper.SamplePlan.Uniform
import Proofs.Upper.CutLifts.Positions
import Proofs.Upper.ShortStep.Theorem

/-! First set the price and precision. Only then choose the
movement assignment. The bound has no dependence on the word
length or the subsequent interval weights. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Retain Matrix
open Linear.Grouping Travel.Pricing Outer.RankSelection Bounds

variable {d n P D L H C E c e b j : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}


theorem sample_plan : SamplePlan := by
  obtain ⟨c,hc⟩ := price_schedules
  obtain ⟨e,_,he⟩ := uniform_plans
  obtain ⟨v,hv⟩ := variation_price c e
  refine ⟨v,?_⟩
  intro d P D a b G A V I O T x p s hm ho hcut hpay hs
  obtain ⟨L,hl,hl₁,hd,hj,hchoose⟩ := hc d P D hm.dim hm.width
  obtain ⟨C,hC,hplan⟩ := he L hl₁ (d+1) d (Fintype.card (Tests d P))
    hd ((Nat.le_succ _).trans hd) hj
  obtain ⟨S,hg,hi,hp,hvalid,hshort,hspace,hcuts⟩ := hm.record hcut
  have hG : BoundUpdates S.graph D := hg.symm ▸ hm.updates
  obtain ⟨K,fi,⟨W⟩⟩ := hchoose S O T x s (pricePower C (denominator L C)) ho
    hvalid hG hshort (by rwa [hp]) hs
  have hb := W.actual.budget
  have ht := W.actual.totals
  rw [hi,hp] at hb
  simp only [hp] at ht
  exact ⟨W.moves,W.rate,⟨hcuts _ W.actual.offers,W.actual.paid,hb,ht⟩,
    W.uniform hG ho hplan hspace (hv d D L C hm.dim hl hC)⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
