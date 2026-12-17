import Statements.VisitRetention
import Proofs.Upper.VisitPlan.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}
variable {H M : ℕ} {base : Fin n → Config d}

/-- Record the base of each offer. The last clause places any new
offers at these same cuts, including repeated occurrences. -/
theorem record_positions (hs : OfferedList G A a b p)
    (hi : ∀ k, a ≤ k → k ≤ b → ∀ v, OfferedAt G A k v → I.admits v) :
    ∃ (n : ℕ) (base : Fin n → Config d) (old : Fin n → Stock d),
      let S : Positions d n P := ⟨G,A.waiting,I,base,old⟩
      List.ofFn old = p ∧ S.Valid ∧ ∀ f, (∀ t, S.offers t (f t)) →
        OfferedList G A a b (List.ofFn f) := by
  induction hs with
  | @nil a b hab =>
    refine ⟨0,Fin.elim0,Fin.elim0,by simp,⟨fun t => Fin.elim0 t,fun t => Fin.elim0 t⟩,fun _ _ => ?_⟩
    rw [List.ofFn_zero]
    exact .nil hab
  | @cons a b k v m ha hb hv _ ih =>
    obtain ⟨z,hz,ho⟩ := hv
    obtain ⟨n,base,old,hm,hs,hf⟩ := ih (fun t ht => hi t (ha.trans ht))
    let base' : Fin (n+1) → Config d := Fin.cons z base
    let old' : Fin (n+1) → Stock d := Fin.cons v old
    refine ⟨n+1,base',old',?_,⟨?_,?_⟩,?_⟩
    · simp only [List.ofFn_succ,old',Fin.cons_zero,Fin.cons_succ,hm]
    · intro t
      cases t using Fin.cases with
      | zero => exact ho
      | succ t =>
        simpa only [Positions.offers,base',old',Fin.cons_succ] using hs.source t
    · intro t u hu
      cases t using Fin.cases with
      | zero => exact hi k ha hb u ⟨z,hz,hu⟩
      | succ t =>
        apply hs.includes t
        simpa only [Positions.offers,base',Fin.cons_succ] using hu
    intro f h
    rw [List.ofFn_succ]
    refine .cons ha hb ⟨z,hz,h 0⟩ (hf (fun i => f i.succ) ?_)
    intro t
    simpa only [Positions.offers,base',Fin.cons_succ] using h t.succ

end Retain
end VASS.Ordinary.Raw.Terminal
