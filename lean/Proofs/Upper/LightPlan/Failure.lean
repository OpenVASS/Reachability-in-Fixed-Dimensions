import Statements.LightPlan
import Proofs.Upper.CardSelection.Theorem

/-! A failed end test stores the offending waiting row on the
entire prefix. The induction only needs to accept the smaller
projection with the original silent space and stock tests. -/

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

theorem inherited_test (e : ℕ) :
    ∃ f, 1 ≤ f ∧
    ∀ {d j c L P : ℕ} {Q : Range} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)), Inherited Q e c j → Scene G A H L → P ≤ L →
      (∀ p, p < rankOn H A.waiting → Q j p (silentSpace H A.waiting) T) →
      SelectionTest (held G A T c j) (unrestricted G A P) (fun B => price f (L+B)) := by
  obtain ⟨u,hu⟩ := failure_size e
  obtain ⟨v,hv⟩ := visit_cones
  let f := u+v+2
  refine ⟨f,by unfold f;omega,?_⟩
  intro d j c L P Q G A H T ih sc hP hd
  refine ⟨fun _ _ he => price.mono le_rfl (Nat.add_le_add_left he _),?_,?_,?_⟩
  · intro B
    have h₁ := (hv d P).2.1
    have h₂ : P + visitCap d P P ≤ elementary v (d+P) :=
      (Nat.add_le_add_right (Nat.le_add_left ..) _).trans h₁
    have h₃ : d+P ≤ L+B+(L+B) := by have := sc.dim;omega
    exact h₂.trans ((elementary_mono _ h₃).trans
      ((selectionCost.pad (by decide : 2 ≤ 3) (le_refl 1) (le_refl v)).trans
        ((selectionCost.doubled (by decide) le_rfl).trans
          (price.mono (by unfold f;omega) le_rfl))))
  · exact fun B => (show 1 ≤ L+B+f by unfold f;omega).trans (selectionCost.ge ..)
  intro B h a l x cs hcs hl hn hf _ hp
  unfold AllRaised at hf
  push Not at hf
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨K,C,o⟩ := store_failure G A H i sc.run sc.space sc.active hl (le_refl B)
    (Unraised.mem.mpr ⟨hi,hf⟩)
  have hL : L ≤ L+L*Store.width B := Nat.le_add_right ..
  have sc' := sc.store o hL (o.length.trans ((Nat.mul_le_mul_right _ sc.length).trans
    (Nat.le_add_left ..)))
  have hc := o.count.ge
  have ho : OfferedList G A a l (moves cs) := hcs.source (hcs.nonnil hn)
  apply hold _ (List.length_pos_of_ne_nil hn)
  refine Plan.lift (ih K C _ T x _ sc' ?_ hc ((o.lists hc).mp ho) hp
    ((hu L B).trans (price.mono (by unfold f;omega) le_rfl))) o.toOfferStore hc
  rw [o.silent]
  exact hd _ (by have := o.projected;omega)

theorem few_visits :
    ∀ e, ∃ f, ∀ {d j c L a b P k : ℕ} {Q : Range} (G : List (Arc d)) (A : Chunk d)
      (H : Space d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    Inherited Q e c j → Scene G A H L → P ≤ L →
    (∀ p, p < rankOn H A.waiting → Q j p (silentSpace H A.waiting) T) →
    k ≤ L+1 → Pooled G A a b P k → OfferedList G A a b m → Ledger.Paid T x m → Monotone R →
    Choice G A T x a b m c j (fun B => price f (L+B)) R k 1 := by
  intro e
  obtain ⟨f,hf,ht⟩ := inherited_test e
  refine ⟨f+1,?_⟩
  intro d j c L a b P k Q G A H T x m R ih sc hP hd hk hpo ho hp hR
  obtain ⟨hab,cs,hcs,_,hc,rfl⟩ := sliced ho hpo
  let μ := fun B => price f (L+B)
  apply from_query (μ := μ) hab (hc.trans hk) (fun _ => price.mono (Nat.le_succ _) le_rfl)
    (fun B => price.mul ((show L+1 ≤ L+B+f by omega).trans (selectionCost.ge ..)) le_rfl)
  exact fun _ _ => (isolated (ht G A H T ih sc hP hd) hR hcs trivial hp).raise hc

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
