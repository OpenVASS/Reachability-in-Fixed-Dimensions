import Proofs.Upper.NestedSelection.Select
import Proofs.Upper.ShortStep.Even
import Proofs.Upper.PolarResponse.Bound

/-! A quiet interval has bounded travel relative to its floor. Pay for
the corresponding rank drop on the next scale, so the number of
outer tests is independent of the price and the length of the word. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j f g p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m m' : List (Stock d)}

theorem nested_selection : NestedSelection := by
  obtain ⟨u,hu,hK⟩ := uniform_retention
  obtain ⟨t,ht,hvisit⟩ := VisitTest.create
  obtain ⟨c,hquiet⟩ := deferred_visits
  obtain ⟨e,_,hcap⟩ := spare_cost u c 0 0
  obtain ⟨a,f,hfloor⟩ := rank_three_floor e
  obtain ⟨g,hg⟩ := simple_letters
  let w := a+t+2
  refine ⟨w,f+1+2,g,?_⟩
  intro d P L s r n G A H T x m R p q z hd hp hd' hp' hl hv hslot hg' hsmall hw hs hr
    h₃ h₀ hdim hsign ho hx hpay hR hlen
  let K := selectionCost u 3 1 L
  have hk : 1 ≤ K := (show 1 ≤ L+u by omega).trans (selectionCost.ge ..)
  let μ := fun v => selectionCost w r 1 (L+s+v)
  let I := silent_entrances H A P hg'
  let V := later G A T f (r-1)
  have test : VisitTest G A P μ := relax_test
    (hvisit G H A L P s r hd' hp' hl hv hg' hw hs hr h₀ (by omega))
    (fun _ _ he => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left he _))
    (fun _ => selectionCost.mono (by unfold w;omega) le_rfl le_rfl le_rfl)
  have hb : BoundUpdates G L := fun _ e j => (hv _ e j).trans hp'
  have hret := hK G A T P L hd' hp' hl hb
  have hM (v) : L+s+v+w ≤ μ v := selectionCost.ge ..
  have hX (v) : selectionCost a 3 1 L + s ≤ μ v := by
    have h₁ := selectionCost.mono (by omega : a ≤ a+t+1) h₃ le_rfl
      (by omega : L ≤ L+s+v) (k := 1)
    have h₂ := selectionCost.ge (a+t+1) r 1 (L+s+v)
    apply le_trans _ (selectionCost.product (c := a+t+1) (n := 2) (X := L+s+v) (r := r)
      (by omega) (by omega))
    omega
  obtain ⟨cs,hvcs,hcs,rfl⟩ := visit_word G A P hw hv hslot m ho
  have ht' : SelectionTest V I μ := later_test I T test
  have hn' := hcs.trans (Nat.succ_le_succ hl)
  suffices help : Query V x 0 (A.word.length+1) cs μ R p q
      (testCost d 0 (Fintype.card (Letter d P))) by
    obtain ⟨i,j,hij,hi⟩ := (help.raise (hg d P n hd hp)) p q z le_rfl le_rfl hlen
    refine ⟨i,j,hij,Later.finish (f := f) hi (Nat.zero_le _) (by omega) ?_⟩
    have := hM (R i)
    unfold w at this
    change cs.length ≤ μ (R i)
    omega
  refine hquiet G A T V I (L+1) K μ R p q ht' hR hk hret ?_ 0 _ x cs hvcs hn' hx hpay
  intro i j y ds hvd hn hy hp'' hq
  by_cases hne : ds = []
  · subst ds
    cases hvd
    exact V.direct (Cover.nil (L := P) (fun _ hi => hp''.start hi))
  obtain ⟨l,α,rfl,_,hle,ho',hα,hfloor',htravel⟩ :=
    quiet_input hq hk hn hvd hne hp'' (hcap d P L hd' hp').2.1
  exact later_of_selects (by omega : 2 ≤ r-1) (List.length_pos_of_ne_nil hne) (hX (R p))
    (fun S hm => hfloor G A H T S y (moves ds) α hd' hl hb hg' hsmall hw hs hr (by omega)
      (by omega) hdim hsign hle ho' hy hp'' hα hfloor' htravel hm)

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
