import Proofs.Upper.VisitReadings.Theorem
import Proofs.Upper.QuietPayment.Cost

/-! The number of profile labels includes all subsets of letters and all subsets of coordinate comparisons. Their cost remains elementary in the entering parameters. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {K : Space d} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}

open Budget Bounds

theorem reading_bound : ∃ c, ∀ d P k e, readingCount d P k e ≤ elementary c (d+P+k+e) := by
  obtain ⟨b,hb⟩ := letters_bound
  let base (i : ℕ × ℕ × ℕ × ℕ) := i.1 + i.2.1 + i.2.2.1 + i.2.2.2
  have h := elementary_start base
  have hd : Within (elementaryFamily base) (fun i => i.1) :=
    h.lower fun i => by unfold base; omega
  have hp : Within (elementaryFamily base) (fun i => i.2.1) :=
    h.lower fun i => by unfold base; omega
  have hk : Within (elementaryFamily base) (fun i => i.2.2.1) :=
    h.lower fun i => by unfold base; omega
  have he : Within (elementaryFamily base) (fun i => i.2.2.2) :=
    h.lower fun i => by unfold base; omega
  have ht : Within (elementaryFamily base) (fun i => Fintype.card (Letter i.1 i.2.1)) :=
    ((hd.add hp).elementary b).lower fun i => by
      have := hb i.1 i.2.1
      omega
  have hlo := (Within.const 2).pow ht
  have hhi := (Within.const 2).pow (hd.mul (hd.add (.const 1)))
  have hm := (hlo.mul hhi).add (.const 1)
  have hv := (((Within.const 2).mul (hk.add (.const 2))).add (.const 4)).pow hm
  have hc := (((Within.const 2).mul hv).add (.const 2)).pow ((Within.const 2).pow hd)
  obtain ⟨c,hh⟩ := hc.mul (he.add (.const 1))
  refine ⟨c,?_⟩
  intro d P k e
  simpa only [readingCount,count,step,Profile,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,base] using hh (d,P,k,e)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
