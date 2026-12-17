import Proofs.Upper.QuietPayment.Range
import Proofs.Upper.QuietPayment.Cost
import Proofs.Upper.QuietPayment.Visits

/-! The alphabet exponent is independent of both the current size and the number of pieces. A last increase in the access allowance absorbs the total count of selected sites. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain

theorem silent_of_quiet (hs : QuietPayment d r) : SilentPayment d r := by
  obtain ⟨a,ha,test⟩ := VisitTest.create
  obtain ⟨c,hc⟩ := quiet_ranges
  intro b
  obtain ⟨f,g,h⟩ := hs b c
  obtain ⟨w,hw⟩ := alphabet_budget g
  refine ⟨a+f+1,w,?_⟩
  intro G H J C n L P s h₀ U m α hd hp hd' hp' hl hg hm hj hresp hr hs' late hα ho hm'
    R p q z hR hi hj' k hn
  let T := J \ C.waiting
  let l := elementary g n + 1
  let μ := fun v => selectionCost (a+f) r l (L+s+v)
  let I := Alphabet.silent_entrances H C P hg
  obtain ⟨K,hk,hK,hq⟩ := h G H J C n L P s h₀ U hd hp hd' hp' hl hg hm hj hresp hr hs' late
  have hl' : 1 ≤ l := Nat.succ_pos _
  have ht : VisitTest G C P μ := by
    apply Alphabet.relax_test (test G H C L P s r hd' hp' hl late.letters.1 hg
      late.good.run late.good.entry (fun _ he => hresp _ (late.waiting he)) late.projected.le hr)
    · exact fun _ _ he => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left he _)
    exact fun v => selectionCost.mono (Nat.le_add_right ..) le_rfl hl' le_rfl
  let D := ratio c d P (L+1) K
  have he : Alphabet.OnClass G C T I (Quiet T (L+1) K D) (L+1) μ R p q l := by
    intro i j x cs hv hn hx hpay hquiet
    have hq' := hq R p q hR hi hj' i j x cs hv hn hx hpay hquiet
    exact hq'.widen (fun _ => selectionCost.mono (Nat.le_add_left ..) le_rfl le_rfl le_rfl)
  obtain ⟨hD,rule⟩ := hc G C T (L+1) K hk hK
  obtain ⟨cs,hv,hcs,rfl⟩ := visit_word G C P late.good.run late.letters.1
    (fun Z hz => (late.letters.2 G (List.Subset.refl _) Z hz).1) m ho
  have hcs' := hcs.trans (Nat.succ_le_succ hl)
  have hh := Alphabet.letters ht hR he rule hD hK hk Finset.univ 0 (C.word.length+1)
    α cs hv hcs' hα hm' (fun _ _ => Finset.mem_univ _)
  obtain ⟨hlk,htk⟩ := hw d n P hd hp
  rw [Finset.card_univ] at hh
  obtain ⟨x,y,hxy,hcov⟩ := (hh.raise htk) p q z le_rfl le_rfl hn
  refine ⟨x,y,hxy,?_⟩
  have svc := hcov 0 C.word.length le_rfl le_rfl (Nat.zero_le _)
  exact svc.relax (selectionCost.mono (Nat.le_succ _) le_rfl hlk le_rfl) le_rfl
    ((site_total hr hl' (by omega : cs.length ≤ L+s+R x+(a+f))).trans
      (selectionCost.mono le_rfl le_rfl hlk le_rfl))

theorem quiet_scan (hs : QuietPayment d r) : PaidScan d r :=
  silent_scan (silent_of_quiet hs)

theorem eight_from_quiet (hs : QuietPayment 8 3) : EightUpper :=
  eight_from_silent (silent_of_quiet hs)

end VASS.Ordinary.Raw.Terminal.Outer
