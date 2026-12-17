import Statements.HardPayment
import Proofs.Upper.ActualLedger.Pay
import Proofs.Upper.FreeSelection.Theorem

/-! Use one test per letter when the entering stock covers every debit. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem Payment.relax {M T N D : ℕ} (hp : Payment G J C E M T m) (hm : M ≤ N) (ht : D ≤ T) :
    Payment G J C E N D m := by
  obtain ⟨t,hu,hn,he,hpaid⟩ := hp
  exact ⟨t,hu.relax hm ht,hn.trans hm,he,hpaid⟩

theorem free_payment : ∃ f, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (L P B r k s h U E : ℕ) (m : List (Stock d)),
    d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → Responsive J H → 2 ≤ r →
    Late G H J C P B r k L s h U → ActualLedger G H C E m →
    Ledger.FreeOrder (J \ C.waiting) (opening C E) m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R →
    p + Scan.width d (Fintype.card (Letter d P)+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Payment G J C E (selectionCost f r 1 (L+s+R x)) (R y) m := by
  obtain ⟨f,hf⟩ := free_selection
  refine ⟨f,?_⟩
  intro d G H J C L P B r k s h U E m hd hp hl hg hj hr h₀ ha hfree R p q z hR hq
  have hs : Responsive C.waiting H := fun i hi => hj i (h₀.waiting hi)
  obtain ⟨x,y,hxy,t,ht,hn,he,h⟩ := hf G H C L P s r R p q z m hd hp hl h₀.letters.1
    (fun Z hz => (h₀.letters.2 G (List.Subset.refl _) Z hz).1) hg h₀.good.run
    h₀.good.entry hs h₀.projected.le hr hR hq ha.source
  exact ⟨x,y,hxy,t,ht,hn,he.1,h _ _ hfree⟩

end VASS.Ordinary.Raw.Terminal.Outer
