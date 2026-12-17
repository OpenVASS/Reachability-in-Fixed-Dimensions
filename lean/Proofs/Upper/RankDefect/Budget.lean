import Statements.RankDefect
import Proofs.Upper.ActualLedger.Window

/-! Charge both sides and the planar tests to the data fixed on entry.
The padding exponent is independent of d and of the predecessor rank. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

open Budget

def requestWidth (d g n : ℕ) := elementary g n + 1 + StockPath.contactCost d

private structure Input where
  d : ℕ
  n : ℕ
  le : d ≤ n

theorem request_budget (g : ℕ) :
    ∃ l, ∀ d n, d ≤ n →
      let k := elementary l n + 1
      n+d+1 ≤ k ∧ elementary g n + 1 ≤ k ∧ (d+d)*requestWidth d g n ≤ k := by
  have hn := elementary_start Input.n
  have hd : Bounds.Within (elementaryFamily Input.n) Input.d := hn.lower Input.le
  have h := (hn.elementary g).add (.const 1)
  have hw := h.add (StockPath.contactBound hd)
  obtain ⟨l,hl⟩ := ((((hn.add hd).add (.const 1)).add h).add ((hd.add hd).mul hw))
  refine ⟨l,?_⟩
  intro d n he k
  have h' : n+d+1+(elementary g n+1)+(d+d)*requestWidth d g n ≤ elementary l n :=
    hl ⟨d,n,he⟩
  unfold k
  omega

theorem Reply.part {M T : ℕ} (h : Reply G J C E M T) : Scales.Part G J C E M T := by
  obtain ⟨t,hl,hn,hp,hf⟩ := h
  exact ⟨t,hl,hn,hp,hf⟩

end VASS.Ordinary.Raw.Terminal.Outer
