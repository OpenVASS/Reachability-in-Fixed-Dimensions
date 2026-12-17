import Proofs.Upper.LongWord.Inherited

/-! At the second test there are three direct sources of a plan.
The small ranges have already been solved. A lower sum can wait
for the next level. A short visit list can be tested individually.
This leaves a single case with an entering alphabet. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}
variable {Q : Range} {Z : Space d} {B' : ℕ}

open Alphabet

variable {D₀ Q₀ Q₁ : Range} {g₀ g₁ f₀ f₁ : ℕ}

theorem LongAt.choice (hrule : LongAt Q r c f g) (sc : Scene G A H L)
    (hd : Q r (rankOn H A.waiting) (silentSpace H A.waiting) T)
    (hP : P ≤ L) (hpo : Pooled G A a b P k) (hk : k ≤ L+1) (ho : OfferedList G A a b m)
    (hp : Ledger.Paid T x m) (hR : Monotone R) :
    Choice G A T x a b m c (r-1) (fun B => price f (L+B)) R (elementary g (d+P)) 1 := by
  obtain ⟨hab,cs,hcs,hpool,hc,rfl⟩ := sliced ho hpo
  intro i l z hw
  simp only [one_mul]
  exact hrule G A H T x cs R sc hd hP hab hcs hpool (hc.trans hk) hp hR i l z hw

theorem word_step (g : ℕ) :
    ∃ g₁ b, ∀ e f, ∃ f₁, ∀ {r c : ℕ} {Q Q₀ Q₁ : Range},
      3 ≤ r → b ≤ c → Inherited Q₀ e c (r-1) → LongAt Q r c f g →
      (∀ {d p} (V : Space d) T, Q₁ r p V T →
        LightWord r p V T ∨ Q₀ (r-1) p V T ∨
          (Q r p V T ∧ ∀ l, l < p → Q₀ (r-1) l V T)) →
      WordAt Q₁ r c f₁ g₁ := by
  obtain ⟨_,b,w,v,hlight⟩ := light_plan
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨u,hu⟩ := (h.elementary v).pair h
  obtain ⟨s,hs⟩ := (h.elementary u).pair ((h.add h).elementary g)
  refine ⟨s,b,?_⟩
  intro e f
  obtain ⟨t,hfew⟩ := few_visits e
  let f₁ := w+e+f+t
  refine ⟨f₁,?_⟩
  intro r c Q Q₀ Q₁ hr hc ih hw cases d L a l P n k G A H T x m R sc hd hn hP hk halt hpo ho hp hR
  have lift {y i : ℕ} (hf : y ≤ f₁) (hi : i ≤ elementary s n)
      (ans : Choice G A T x a l m c (r-1) (fun B => price y (L+B)) R i 1) :
      Choice G A T x a l m c (r-1) (fun B => price f₁ (L+B)) R (elementary s n) 1 :=
    ans.relax hi (fun _ => price.mono hf le_rfl) (fun _ => Nat.mul_le_mul_left _
      (price.mono hf le_rfl))
  suffices Choice G A T x a l m c (r-1) (fun B => price f₁ (L+B)) R (elementary s n) 1 by
    intro p q z hlen
    simpa only [one_mul] using this p q z hlen
  rcases cases _ _ hd with h|h|⟨h,h'⟩
  · apply lift (show w ≤ f₁ by unfold f₁;omega) ((hu n).1.trans (hs n).1)
    intro p q z hlen
    simp only [one_mul]
    exact (hlight c hc).2 G A H T x m R hr sc h hn hP hk halt hpo ho hp hR p q z hlen
  · exact inherit_early ih sc h (pooled_end hpo ho) ho hp (by unfold f₁;omega)
  rcases halt with hP'|hk'
  · exact lift (by unfold f₁;omega)
      ((elementary_mono g (Nat.add_le_add hn hP')).trans (hs n).2)
      (hw.choice sc h hP hpo hk ho hp hR)
  exact lift (by unfold f₁;omega) (hk'.trans ((hu n).2.trans (hs n).1))
    (hfew G A H T x m R ih sc hP h' hk hpo ho hp hR)

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
