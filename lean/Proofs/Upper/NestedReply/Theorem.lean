import Proofs.Upper.NestedReply.Full

/-! At predecessor index three, excess rank forces the long prescribed
case in dimension eight. If the graph omits a dimension the elementary
planar payment suffices. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z M N : ℕ}

theorem three_requests : ThreeRequests := by
  intro b
  obtain ⟨a,g,ha⟩ := nested_full b
  obtain ⟨f,hf⟩ := Scales.pick
  obtain ⟨l,hl⟩ := window_budget 8 g
  refine ⟨a+f,l,?_⟩
  intro d G H J C n L s h U hd hd' hn hv hg hj hw _ ho hs
  obtain ⟨he,P,hp,hp',h₀,_⟩ := hs.eight hg hj hw ho rfl
  subst d
  have hk := (hl n P hd hp).2.1
  by_cases he : cycleSpace G = H
  · have ht : elementary g n ≤ elementary l n := by unfold per_chunk at hk;omega
    exact (ha G H J C n L P s h U (by decide) hd hp hd' hp' hn hv he hw h₀).relax
      (Nat.le_add_right ..) ht
  have hdim := dim_lt (lt_of_le_of_ne hg he)
  have hh : dimension (silentSpace (cycleSpace G) C.waiting) ≤ 2 := by
    have := rank_sum H C.waiting
    have := rank_sum (cycleSpace G) C.waiting
    have := h₀.projected
    have := h₀.actual
    have := h₀.silent
    omega
  have hcost : StockPath.contactCost 8 ≤ elementary l n + 1 := by unfold per_chunk at hk;omega
  have hprice : Priced G J C n L 3 s h U f l := by
    apply Priced.of_request hcost
    intro R p q hR h₁ h₂
    subst s h
    exact hf G (cycleSpace G) J C L U R p q 3 _ hd' hn hv (fun _ _ h => closed_space h)
      h₀.good (by decide) (Nat.succ_pos _) (.inl (.inr hh)) hR
  exact hprice.nested.relax (Nat.le_add_left ..) le_rfl

theorem all_of_further (h : FurtherRequests) : AllRequests :=
  merge_requests three_requests h

end VASS.Ordinary.Raw.Terminal.Outer
