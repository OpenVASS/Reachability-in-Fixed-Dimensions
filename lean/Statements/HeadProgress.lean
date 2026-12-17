import Statements.ScanProgress
import Statements.FrameDrop

/-! Full-rank original visits in HD §4. A bounded coordinate can be
handled before any revocations. Both later kinds of price leave one
interval, even if its new graph has many components. -/

namespace VASS.Ordinary.Raw.Terminal

open Budget Linear Linear.Ordered Linear.Grouping

noncomputable section

namespace Head

variable {d : ℕ}

def entry (L : ℕ) := L+L*L+1

def box (d n M R : ℕ) := Lineup.priceLimit M + Panel.boxSize d 1 M R 0 n

def Split (F : Journey d) (L B : ℕ) :=
  let K := L*Store.width B
  ∃ s : Chain d, Chain.Ready K s ∧ s.Represents F.graph F.start F.finish ∧
    Chain.above d s = 0 ∧ s.size ≤ 2*K+1

def Into (F : Journey d) (L K : ℕ) :=
  ∃ Z H t, Refines Z F ∧ Framed Z H K ∧
    ((t = Tier.framed ∧ dimension H + 1 = d ∧ Positive H ∧ LocalBound Z (entry L)) ∨
     (t = Tier.last ∧ dimension H + 2 = d)) ∧
    ∀ (B : ℕ) (u v : List (Pending d)) a b,
      let l := u ++ (⟨.original,a⟩ : Pending d)::v
      let r := u ++ (⟨t,b⟩ : Pending d)::v
      Pending.Change B l r ∧ Pending.total B r < Pending.total B l

end Head

def HeadProgress : Prop :=
  ∃ a b, ∀ {d : ℕ} (F : Journey d) (L : ℕ),
    d ≤ L → Chain.Ready L (.visit F) → cycleRank F.graph = d →
    let B := elementary a L
    Head.Split F L B ∨
    ∀ (U V : Finset (Fin d)) (X : ℕ),
      (∀ i ∈ U, F.start.stock i ≤ X) → (∀ i ∈ V, F.finish.stock i ≤ X) →
      Head.Into F L (elementary b (Head.entry L + (B+(X+1)*B))) ∨
      ∃ n, ∃ I : Panel d 1 n, First F Finset.univ U V B I ∧
        ∀ M R m f, I.Reported (History.one F) M R 0 m f →
          Head.Into F L (elementary b (Head.entry L + Head.box d F.graph.length M R))

end
end VASS.Ordinary.Raw.Terminal
