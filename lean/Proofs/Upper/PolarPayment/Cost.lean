import Proofs.Upper.ReadingBlock.Theorem
import Proofs.Upper.VisitReadings.Cost
import Proofs.Upper.SparePayment.Cost

/-! The denominator and the two additional site charges have one elementary bound in the current data. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

open Budget Bounds

theorem section_cost (z c l u v w : ℕ) : ∃ f, ∀ d P L M K,
    let D := sectionWidth d P L M K z c l
    let n := 2*(L+1)
    D + plainCost u v d L M D + pieces d n K (ratio w d P n K)*(4*d+2)
      ≤ elementary f (d+P+L+M+K) := by
  let base (i : ℕ × ℕ × ℕ × ℕ × ℕ) := i.1 + i.2.1 + i.2.2.1 + i.2.2.2.1 + i.2.2.2.2
  have h := elementary_start base
  have hd : Within (elementaryFamily base) (fun i => i.1) :=
    h.lower fun i => by unfold base; omega
  have hp : Within (elementaryFamily base) (fun i => i.2.1) :=
    h.lower fun i => by unfold base; omega
  have hl : Within (elementaryFamily base) (fun i => i.2.2.1) :=
    h.lower fun i => by unfold base; omega
  have hm : Within (elementaryFamily base) (fun i => i.2.2.2.1) :=
    h.lower fun i => by unfold base; omega
  have hk : Within (elementaryFamily base) (fun i => i.2.2.2.2) :=
    h.lower fun i => by unfold base; omega
  have hn := (Within.const 2).mul (hl.add (.const 1))
  have hc := ((Placed.chunkBound hd (hp.mul hp)).mul hp).mul hp
  have ht := (hd.add hn).add hc
  have hb := ht.elementary l
  have hr := ((hd.add hk).add (.const 2)).pow (hn.add (.const 1))
  have hf := (ht.elementary c).mul ((Within.const 2).add hr)
  have h₁ := (Within.const 2).mul (((hd.add hl).elementary z).add (.const 1))
  have h₂ := hb.mul ((hb.mul hf).add (.const 1))
  have h₃ := (hr.add hf).add hf
  have h₄ := ((Within.const 2).mul hm).add (.const 1)
  have h₅ := ((((Within.const 4).mul h₁).mul h₄).mul h₂).add (.const 1)
  have hD := (h₁.mul (((Within.const 4).mul h₃).add (.const 1))).mul (h₅.pow hd)
  have hX := (((Within.const 4).mul hd).add (.const 2))
  have ha := (((hd.add hl).elementary u).mul (h₄.mul hD)).add (.const 1)
  have hj := (((hd.add hl).elementary v).add (.const 1)).mul ha
  have hY := ((((Within.const 2).mul hj).mul hm).add (.const 1)).mul hX
  have he := (ht.elementary w).mul ((hn.mul hk).add (.const 1))
  have hi := ((hk.mul he).add hr).mul (hk.pow hn)
  have hZ := ((((Within.const 2).mul hd).mul hi).add (.const 1)).mul hX
  obtain ⟨f,hf⟩ := (hD.add hY).add hZ
  exact ⟨f,fun d P L M K => hf (d,P,L,M,K)⟩

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
