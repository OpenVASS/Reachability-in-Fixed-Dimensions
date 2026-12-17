import Proofs.Upper.ReducedHigher.Cases
import Proofs.Upper.ReducedHigher.Support
import Proofs.Upper.KernelSupport.Theorem
import Proofs.Upper.RankDefect.Theorem

/-! The same two payment assumptions suffice for the entire sweep.
The numerical constants are chosen uniformly before the dimension. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

theorem reduced_rank (hh : UniformRoom) (higher : ReducedHigher) : RankRequests := by
  intro b
  obtain ⟨a,f,ha⟩ := kernel_long hh b
  obtain ⟨u,g,hu⟩ := support_selection
  obtain ⟨c,v,hc⟩ := higher b
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨l,hl⟩ := ((e.elementary f).add (e.elementary g)).add (e.elementary v)
  refine ⟨a+u+c,l,?_⟩
  intro d G H J A n L r s h U hr hd hd' hn hv hg hj hw hB ho hs
  have hcost : elementary f n + elementary g n + elementary v n ≤ elementary l n := hl n
  by_cases h₁ : Resistant G J A L r s h
  · by_cases h₂ : Remainder G H A n L r
    · have hr' : 4 ≤ r := by
        by_contra! h
        exact hs.eight_outside hg hj hw ho (by omega) h₂
      exact (hc G H J A n L r s h U hr' hd hd' hn hv hg hj hw hB ho hs h₁ h₂).relax
        (by omega) (by omega)
    obtain ⟨hlong,hafter,hno,he⟩ := hs.outside hg ho h₂
    exact (ha G H J A n L s h U hr hd hd' hn hg hj ho hs hlong hafter hno he).relax
      (by omega) (by omega)
  exact (hu G J A n L r s h U (by omega) hd hd' hn hv hs.good h₁).relax
    (by omega) (by omega)

theorem reduced_higher (hh : UniformRoom) (higher : ReducedHigher) : HigherRequests := by
  intro b
  obtain ⟨c,g,hcg⟩ := reduced_rank hh higher b
  refine ⟨c,g,?_⟩
  intro d G H J A n L r s h U hr
  exact hcg G H J A n L r s h U (by omega)

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem paired_reduced (hh : UniformRoom) (higher : ReducedHigher) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_requests (reduced_rank hh higher)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
