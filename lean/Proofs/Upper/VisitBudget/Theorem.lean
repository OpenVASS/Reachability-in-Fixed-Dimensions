import Proofs.Upper.VisitBudget.Pay
import Proofs.Upper.FrameStore.Cost

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {j : Fee d P} {a₀ : PriceCode d P} {s₀ : Row d}

theorem fees (d P : ℕ) :
    Fintype.card (Fee d P) = (2*rowBound d P+1)^d + (d+d) := by
  simp only [Fee,PriceCode,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin]

theorem budget_bound {X : Type} {F : Bounds.Family X} {D H : X → ℕ}
    (hd : Bounds.Within F D) (hp : Bounds.Within F H) :
    Bounds.Within F (fun i => Fintype.card (Fee (D i) (H i)) + rowBound (D i) (H i)) := by
  simp only [fees]
  have hm := ((Placed.chunkBound hd (hp.mul hp)).mul hp).mul hp
  have hn := (((Bounds.Within.const 2).mul hm).add (.const 1)).pow hd
  have hb := Framed.box_bound (((Bounds.Within.const 2).mul hd).add hn) hn (hm.add (.const 1))
  exact (((((Bounds.Within.const 2).mul hb).add (.const 1)).pow hd).add (hd.add hd)).add hb

theorem visit_budget : VisitBudget := by
  let x (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hp : Bounds.Within (elementaryFamily x) Prod.snd := h.lower fun _ => Nat.le_add_left ..
  obtain ⟨c,hc⟩ := budget_bound hd hp
  refine ⟨c,fun d P => ⟨hc (d,P),fun I => ⟨row_bounded I,?_,spent_append I,fun _ _ => budget_iff⟩⟩⟩
  intro v hv
  exact spent_nonneg (by simpa using hv)

end Retain
end VASS.Ordinary.Raw.Terminal
