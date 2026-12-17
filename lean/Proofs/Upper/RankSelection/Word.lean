import Proofs.Upper.RankSelection.Test

/-! With one unit of rank to lose, either the alphabet or the
number of visits suffices to count all tests. Prices depend on
the actual graph only in the local bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

open Alphabet

theorem word (e : ℕ) :
    ∃ f, 1 ≤ f ∧ ∀ {d r c L a b P k : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (R : ℕ → ℕ),
      3 ≤ r → Ranked e c (r-1) → Scene G A H L → P ≤ L →
      let V := silentSpace H A.waiting
      SmallKernel V L → (∃ z ∈ V, Available T z) →
      0 < rankOn V T → rankOn H A.waiting + rankOn V T ≤ 2*r+1 →
      a ≤ b → Visits G A a (b+1) cs → cs.length ≤ L+1 → x ∈ V →
      Ledger.Paid T x (moves cs) → Monotone R →
      (testCost d 0 (Fintype.card (Letter d P)) ≤ k ∨ cs.length ≤ k) →
      Choice G A T x a b (moves cs) c (r-1) (fun B => price f (L+B)) R k 1 := by
  obtain ⟨u,hu,hK⟩ := uniform_retention
  obtain ⟨v,hquiet⟩ := deferred_visits
  obtain ⟨s,_,hcap⟩ := spare_cost u v 0 0
  obtain ⟨w,hw⟩ := floor_plan e s
  obtain ⟨f,hf,hf',ht⟩ := visit_test e w
  refine ⟨f+1,Nat.succ_pos _,?_⟩
  intro d r c L a b P k G A H T x cs R hr ih sc hP V hs hz hdim hd hab hcs hn hx hp hR hk
  let μ := fun B => price f (L+B)
  let I := silent_entrances H A P sc.space
  let U := held G A T c (r-1)
  have test : SelectionTest U I μ := ht G A H T hr ih sc hP hs hz hd
  apply from_query (μ := μ) hab hn (fun _ => price.mono (Nat.le_succ _) le_rfl)
    (fun B => price.mul ((show L+1 ≤ L+B+f by omega).trans (selectionCost.ge ..)) le_rfl)
  intro p q
  rcases hk with hk|hk
  · let K := price u L
    have h₁ : 1 ≤ K := (show 1 ≤ L+u by omega).trans (selectionCost.ge ..)
    have h₂ := hK G A T P L sc.dim hP sc.length sc.updates
    apply Query.raise _ hk
    refine hquiet G A T U I (L+1) K μ R p q test hR h₁ h₂ ?_ a _ x cs hcs hn hx hp
    intro l j y ds hv hn' hy hp' hq
    by_cases hne : ds = []
    · subst ds
      cases hv
      exact U.direct (Cover.nil (L := P) (fun _ hi => hp'.start hi))
    obtain ⟨i,α,rfl,_,hle,ho,hα,hfloor,htravel⟩ :=
      quiet_input hq h₁ hn' hv hne hp' (hcap d P L sc.dim hP).2.1
    exact hold (hw G A H T y _ α hr ih sc hs hz hdim hd hle ho hy hp' hα hfloor htravel
      (price.mono hf (Nat.le_add_right ..))) (List.length_pos_of_ne_nil hne)
  exact (isolated test hR hcs hx hp).raise hk

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
