import Proofs.Upper.PolarResponse.Theorem
import Proofs.Upper.StripCells.Theorem

/-! Visit-by-visit selection when it is the number of visits that
is bounded before the height is chosen. No price is needed here. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}

namespace Piece

theorem counted (ht : VisitTest G C P μ) (hR : Monotone R)
    (hv : Visits G C a b cs) (hp : Ledger.Paid S x (moves cs)) :
    Alphabet.Ask G C S x a b cs μ R p q cs.length := by
  induction hv generalizing x with
  | nil => exact Alphabet.Ask.nil fun _ h => hp.start h
  | @cons D b cs hd hw ih =>
    have h := hp
    rw [moves_cons] at h
    simpa only [List.length_cons,Nat.add_comm 1] using
      Alphabet.ask_cons ht hR (.cons hd hw) hp (ih h.last)

theorem bounded :
    ∃ f, ∀ {d L r s a b n P X : ℕ} (G K : List (Arc d)) (A C : Chunk d) (H : Space d)
      (S : Finset (Fin d)) (R : ℕ → ℕ) (p q z : ℕ) (x : Stock d) (m : List (Stock d)),
      d ≤ L → P ≤ L → K.length ≤ L → n ≤ X → OfferStore G A K C →
      Run K C.start C.word C.finish → (∀ i ∈ C.waiting, C.start.stock i ≤ s) →
      BoundUpdates K P → cycleSpace K ≤ H → Responsive C.waiting H →
      2 ≤ r → rankOn H C.waiting ≤ r+1 → Monotone R →
      p + Scan.width d (n+z) ≤ q → b ≤ C.word.length →
      Pooled K C a b P n → OfferedList G A a b m → Ledger.Paid S x m →
      ∃ u v, WindowLeft d p q z u v ∧
        let M := selectionCost f r 1 (X+L+s+R u)
        Service G A S x a b M (R v) M m := by
  obtain ⟨f,_,hvisit⟩ := VisitTest.create
  refine ⟨f+1,?_⟩
  intro d L r s a b n P X G K A C H S R p q z x m hd hP hl hn o hw hs hv hg hr h₂ hr' hR
    hlen hb hpool ho hp
  obtain ⟨cs,hcs,hcs',hpool⟩ := hpool
  have hab : a ≤ b := by have := hcs.le; cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨ds,hds,_,he,hi⟩ := hpool.slice hcs le_rfl hab (Nat.lt_succ_self _) ((o.lists hb).mp ho)
  have nd : ds.length ≤ cs.length := by simpa only [List.length_map] using hi.length_le
  have ht := hvisit K H C (X+L) P s r (by omega) (by omega) (by omega) hv hg hw hs hr hr' h₂
  rw [←he] at hp ⊢
  have ask := counted (p := p) (q := q) ht hR hds hp
  obtain ⟨u,v,h,hcover⟩ := (ask.raise (nd.trans hcs')) p q z le_rfl le_rfl hlen
  have ans := o.service hb (hcover a b le_rfl le_rfl hab)
  exact ⟨u,v,h,ans.relax (selectionCost.mono (Nat.le_succ _) le_rfl le_rfl le_rfl)
    le_rfl (selectionCost.product h₂ (by omega))⟩

end Piece
end VASS.Ordinary.Raw.Terminal.Outer
