import Statements.DriftHigher
import Proofs.Upper.WideHigher.Theorem
import Proofs.Upper.SupportPrice.Price
import Proofs.Upper.MixedCrossing.Theorem

/-! Eliminate every violation of the drift and component conditions
using a fixed price, before invoking the remaining higher-rank demand. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}
variable {e : ℕ}

theorem drift_requests (higher : DriftHigher a e) : WideHigher e := by
  intro b
  obtain ⟨c,g,hc⟩ := higher b
  obtain ⟨l,u,hl⟩ := support_price a e
  obtain ⟨m,v,hm⟩ := mixed_price
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨t,ht⟩ := ((h.elementary g).add (h.elementary u)).add (h.elementary v)
  refine ⟨c+l+m,t,?_⟩
  intro d G H J A n L r s h U hr hd hd' hn hv hg hj hw hB ho hs h₁ h₂
  have hcost : elementary g n + elementary u n + elementary v n ≤ elementary t n := ht n
  by_cases h₃ : DriftCase G H A n r a e
  · exact (hc G H J A n L r s h U hr hd hd' hn hv hg hj hw hB ho hs h₁ h₃).relax
      (by omega) (by omega)
  by_contra hp
  apply h₃
  refine ⟨h₂,?_,?_⟩
  · intro hu hD hR K hK hlen i hi
    by_contra hx
    have hD' := hD.trans (hw.rank (hs.waiting (hs.good.progress.1 hi))
      (Finset.mem_singleton_self i))
    have hk := (support_short hK.2.1).trans hlen
    exact hp ((hl G H J A i n L r s h U (by omega) hd hd' hn hv hu hg hs.good hi hD'
      hR hk hx).relax (by omega) (by omega))
  intro hH hD hR hcan hback
  obtain ⟨P,hp₁,hp₂,hP⟩ := ho.letters hH
  exact hp ((hm G H J A n L P r s h U (by omega) hd hp₁ hd' hp₂ hP hg hs.good
    hD hR hcan hback).relax (by omega) (by omega))

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem paired_drift {e : ℕ} (hh : UniformRoom) (higher : DriftHigher a e) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_wide hh (drift_requests higher)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
