import Statements.CutOffers
import Statements.LocalGraphs
import Statements.VisitPlan
import Proofs.Upper.Graph.Effects

/-! With one movement per cut, every replacement is indexed by the
same consecutive cuts. A position therefore carries both its offer
predicate and a small graph representing that predicate. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b n D : ℕ} {G : List (Arc d)} {A : Chunk d}
  {p : List (Stock d)} {I : Letter d P}

theorem AtCuts.ofFn_iff (f : Fin n → Stock d) :
    AtCuts G A a b (List.ofFn f) ↔
      a + n = b ∧ ∀ j, OfferedAt G A (a + j.val) (f j) := by
  induction n generalizing a with
  | zero =>
    rw [List.ofFn_zero]
    constructor
    · intro h
      cases h
      exact ⟨rfl, fun j => Fin.elim0 j⟩
    · rintro ⟨rfl,_⟩
      exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · intro h
      cases h with
      | cons hx ht =>
        obtain ⟨hlen,ho⟩ := (ih _).mp ht
        refine ⟨by omega, ?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact hx
        | succ j =>
          rw [Fin.val_succ, show a + (j.val + 1) = a + 1 + j.val by omega]
          exact ho j
    · rintro ⟨hlen,ho⟩
      refine .cons (ho 0) ((ih _).mpr ⟨by omega, ?_⟩)
      intro j
      rw [show a + 1 + j.val = a + j.succ.val by simp; omega]
      exact ho j.succ

theorem AtCuts.positions (hp : AtCuts G A a b p)
    (hi : ∀ k, a ≤ k → k < b → ∀ v, OfferedAt G A k v → I.admits v)
    (hg : Outer.CutGraphs G A D a b) :
    ∃ base : Fin p.length → Config d,
      let S : Positions d p.length P := ⟨G,A.waiting,I,base,p.get⟩
      S.Valid ∧
      (∀ j, Run G A.start (A.word.take (a+j.val)) (base j)) ∧
      (∀ j, ∃ Q ⊆ G, Q.length ≤ D ∧
        S.offers j = Offers Q A.waiting (base j).pc (marking (base j))) ∧
      ∀ f, (∀ j, S.offers j (f j)) ↔ AtCuts G A a b (List.ofFn f) := by
  have hh : AtCuts G A a b (List.ofFn p.get) := by simpa using hp
  obtain ⟨hlen,ho⟩ := (AtCuts.ofFn_iff _).mp hh
  unfold OfferedAt at ho
  choose base hr hx using ho
  have hu (j : Fin p.length) : a + j.val < b := hlen ▸ Nat.add_lt_add_left j.isLt a
  refine ⟨base, ⟨hx, ?_⟩, hr, ?_, ?_⟩
  · intro j v hv
    exact hi _ (Nat.le_add_right ..) (hu j) v ⟨_,hr j,hv⟩
  · intro j
    exact hg _ (Nat.le_add_right ..) (hu j) _ (hr j)
  · intro f
    rw [AtCuts.ofFn_iff]
    constructor
    · exact fun hf => ⟨hlen, fun j => ⟨_,hr j,hf j⟩⟩
    · rintro ⟨_,hf⟩ j
      obtain ⟨z,hz,hv⟩ := hf j
      obtain rfl := (hr j).unique hz
      exact hv

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
