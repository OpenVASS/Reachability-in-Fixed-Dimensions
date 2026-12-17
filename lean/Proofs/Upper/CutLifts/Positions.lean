import Statements.CutLifts
import Proofs.Upper.VisitPreparation.Theorem

/-! Record the exact time of each option including zero
movements. The number of positions can exceed the size bound. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}

theorem get_offer (h : AtCuts G A a b p) (t : Fin p.length) :
    OfferedAt G A (a+t.val) (p.get t) := by
  induction h with
  | nil => exact Fin.elim0 t
  | @cons a b z p hz hp ih =>
    cases t using Fin.cases with
    | zero => exact hz
    | succ t =>
      have he : a+t.succ.val = a+1+t.val := by simp; omega
      rw [he]
      exact ih t

theorem cuts_of_fn (f : Fin n → Stock d) (he : a+n = b)
    (h : ∀ t : Fin n, OfferedAt G A (a+t.val) (f t)) :
    AtCuts G A a b (List.ofFn f) := by
  induction n generalizing a with
  | zero =>
    rw [List.ofFn_zero,← he,Nat.add_zero]
    exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ]
    apply AtCuts.cons (a := a) (h 0)
    refine ih _ (by omega) ?_
    intro t
    have e : a+1+t.val = a+t.succ.val := by simp; omega
    rw [e]
    exact h t.succ

theorem Market.record (hm : Market G A V I D a b) (hp : AtCuts G A a b p) :
    ∃ S : Positions d p.length P, S.graph = G ∧ S.letter = I ∧ List.ofFn S.old = p ∧
      S.Valid ∧ FL.ShortOffers S D ∧ (∀ t z, S.offers t z → z ∈ V) ∧
      ∀ f, (∀ t, S.offers t (f t)) → AtCuts G A a b (List.ofFn f) := by
  choose base hr ho using fun t => get_offer hp t
  let S : Positions d p.length P := ⟨G,A.waiting,I,base,p.get⟩
  have ha (t : Fin p.length) : a ≤ a+t.val := Nat.le_add_right ..
  have hb (t : Fin p.length) : a+t.val < b :=
    (Nat.add_lt_add_left t.isLt a).trans_eq hp.length
  have hc (t : Fin p.length) (z : Stock d) (hz : S.offers t z) :
      OfferedAt G A (a+t.val) z := ⟨base t,hr t,hz⟩
  refine ⟨S,rfl,rfl,List.ofFn_get p,⟨ho,fun t z hz =>
    (hm.offers _ (ha t) (hb t) z (hc t z hz)).2⟩,?_,fun t z hz =>
      (hm.offers _ (ha t) (hb t) z (hc t z hz)).1,
    fun f hf => cuts_of_fn f hp.length (fun t => hc t _ (hf t))⟩
  intro t
  exact hm.graphs _ (ha t) (hb t) (base t) (hr t)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
