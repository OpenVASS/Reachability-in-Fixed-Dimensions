import Proofs.Upper.SidePayment.Theorem
import Proofs.Upper.PaidVisits.Reserve

/-! A request on the replacement of the initial visits is enough.
All old omitted tests remain legal under any further saving of
variation because the full debit is already covered. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem Settles.ask {e k l r : ℕ} {μ τ : ℕ → ℕ}
    (h : Settles G A D S x a C.first us (C::vs))
    (hu : Visits G A a C.first us) (hv : Visits G A C.first e (C::vs))
    (hc : VisitTest G A P μ) (hr : Monotone τ) (ht : AllRaised G A (τ r) C.last)
    (ih : ∀ ds : List (Visit d P), Visits G A a C.first ds → ds.length = us.length →
      Ledger.Paid S x (moves ds) → Alphabet.Ask G A S x a C.first ds μ τ l r k) :
    Alphabet.Ask G A D x a e (us++C::vs) μ τ l r k := by
  obtain ⟨ds,t,hds,hl,hp,hf,ha,hpaid,he⟩ := h
  apply Alphabet.reserve hc hr hu hv ht ha hl hpaid he
  intro i j z hi hj hw
  obtain ⟨u,v,hwin,hcover⟩ := ih ds hds hl hp i j z hi hj hw
  exact ⟨u,v,hwin,fun a b h₁ h₂ h₃ => (hcover a b h₁ h₂ h₃).restore hf⟩

end VASS.Ordinary.Raw.Terminal.Redemption
