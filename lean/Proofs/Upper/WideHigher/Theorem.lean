import Proofs.Upper.GoodOrigin.Theorem
import Proofs.Upper.ReadingWidth.Price
import Proofs.Upper.ReducedHigher.Cases
import Proofs.Upper.ReducedHigher.Support

/-! At maximal after-rank the original graph bound supplies small
generators on every long prescribed graph. A single wide pair is
therefore necessary for this branch to remain. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {e : ℕ}

theorem WideCase.remaining (hc : WideCase G H A n r e) : Remainder G H A n L r := by
  cases hc with
  | short h => exact .short h
  | lower h hl => exact .lower h hl
  | wide h hl hw =>
    obtain ⟨p,hu,_⟩ := hw
    exact .mixed h hl ⟨p,hu⟩

theorem HardPiece.narrow_frame (hs : HardPiece G H J A n L r s h U)
    (hg : cycleSpace G ≤ H) (ho : GoodOrigin G H J A n L r (elementary b (L+s)))
    (hr : ¬WideCase G H A n r e) :
    SmallSpace H L ∧ ¬WidePair A (elementary e n) ∧
      ∃ P, P ≤ n ∧ P ≤ L ∧ KernelFrame G H J A P L r s h U b := by
  have hn : n < G.length := lt_of_not_ge fun h => hr (.short h)
  have ht : r ≤ rankOn H A.after + 3 := by
    by_contra! h
    exact hr (.lower hn (by omega))
  obtain ⟨_,hw,he,P,hp,hp',hf⟩ := hs.top_kernel hg ho.origin hn ht
  have hH : 2*r < dimension H := by
    have := rank_sum H A.waiting
    have := hf.silent
    omega
  exact ⟨ho.small hn hH,fun h => hr (.wide hn he h),P,hp,hp',hf⟩

theorem wide_requests (hh : UniformRoom) (higher : WideHigher e) : GoodRequests := by
  intro b
  obtain ⟨a,f,ha⟩ := width_price hh e b
  obtain ⟨u,g,hu⟩ := support_selection
  obtain ⟨c,v,hc⟩ := higher b
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨l,hl⟩ := ((h.elementary f).add (h.elementary g)).add (h.elementary v)
  refine ⟨a+u+c,l,?_⟩
  intro d G H J A n L r s h U hr hd hd' hn hv hg hj hw hB ho hs
  have hcost : elementary f n + elementary g n + elementary v n ≤ elementary l n := hl n
  by_cases h₁ : Resistant G J A L r s h
  · by_cases h₂ : WideCase G H A n r e
    · have hr' : 4 ≤ r := by
        by_contra! h
        exact hs.eight_outside hg hj hw ho.origin (by omega) h₂.remaining
      exact (hc G H J A n L r s h U hr' hd hd' hn hv hg hj hw hB ho hs h₁ h₂).relax
        (by omega) (by omega)
    obtain ⟨hsmall,hno,P,hp,hp',hf⟩ := hs.narrow_frame hg ho h₂
    exact (ha G H J A n L P s h U hr hd hp hd' hp' hn hg hsmall hj hf hno).relax
      (by omega) (by omega)
  exact (hu G J A n L r s h U (by omega) hd hd' hn hv hs.good h₁).relax
    (by omega) (by omega)

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem paired_wide {e : ℕ} (hh : UniformRoom) (higher : WideHigher e) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_good (wide_requests hh higher)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
