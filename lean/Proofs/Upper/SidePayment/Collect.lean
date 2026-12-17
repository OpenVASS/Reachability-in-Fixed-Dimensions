import Proofs.Upper.SidePayment.Keep
import Proofs.Upper.RangeStock.Max

/-! Only the masses at visit boundaries enter this pass. No size
assumption on the movements of the original visits is needed. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem collect_split (hs : OneSign (silentSpace H A.waiting) D S B)
    (hg : cycleSpace G ≤ H) (hr : PhysicalRetention G A P S K)
    (hv : Visits G A a b cs) (hp : Ledger.Paid S x (moves cs)) (hc : MassCap S x cs α) :
    ∃ ds p q t, Visits G A a b ds ∧ Pass D S x (sideFee K B*α) cs ds p q t := by
  induction hv generalizing x with
  | nil => exact ⟨[],[],[],[],.nil _,.nil (fun _ hi => hp.start hi)⟩
  | @cons C b cs hC _ ih =>
    rw [moves_cons] at hp
    have ht : MassCap S (x+C.moves.sum) cs α := by
      have h : MassCap S x ([C]++cs) α := hc
      simpa using h.right
    obtain ⟨q,z,w,ho,he⟩ := select_split hs hg hr hC hp.first hc.entry ht.entry
    obtain ⟨ds,g,f,t,hd,ht'⟩ := ih hp.last ht
    have hh := valid_replace hC ho
    exact ⟨Retain.replace C q::ds,z::g,w::f,(q.sum+z)::t,.cons hh hd,
      Pass.cons he hh.admits hp.first ht'⟩

end VASS.Ordinary.Raw.Terminal.Redemption
