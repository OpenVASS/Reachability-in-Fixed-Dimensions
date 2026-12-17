import Proofs.Upper.VisitRetention.Positions

/-! Retain the original cut indices in the recording of the
positions. The indices may repeat, as in the offered list. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b : ℕ} {G : List (Arc d)} {A : Chunk d}
  {p : List (Stock d)} {I : Letter d P}

theorem record_positions_with_cuts (hs : OfferedList G A a b p)
    (hi : ∀ k, a ≤ k → k ≤ b → ∀ v, OfferedAt G A k v → I.admits v) :
    ∃ (n : ℕ) (base : Fin n → Config d) (old : Fin n → Stock d),
      let S : Positions d n P := ⟨G, A.waiting, I, base, old⟩
      List.ofFn old = p ∧ S.Valid ∧
        (∀ f, (∀ t, S.offers t (f t)) → OfferedList G A a b (List.ofFn f)) ∧
        ∃ cut : Fin n → ℕ, Monotone cut ∧
          ∀ t, a ≤ cut t ∧ cut t ≤ b ∧ Run G A.start (A.word.take (cut t)) (base t) := by
  induction hs with
  | @nil a b hab =>
    refine ⟨0, Fin.elim0, Fin.elim0, by simp,
      ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩, ?_,
      ⟨Fin.elim0, fun {i} _ _ => Fin.elim0 i, fun t => Fin.elim0 t⟩⟩
    intro f _
    rw [List.ofFn_zero]
    exact .nil hab
  | @cons a b k v m ha hb hv _ ih =>
    obtain ⟨z, hz, ho⟩ := hv
    obtain ⟨n, base, old, hm, hs, hf, cut, hc, hcut⟩ :=
      ih (fun t ht => hi t (ha.trans ht))
    let base' : Fin (n+1) → Config d := Fin.cons z base
    let old' : Fin (n+1) → Stock d := Fin.cons v old
    let cut' : Fin (n+1) → ℕ := Fin.cons k cut
    refine ⟨n+1, base', old', ?_, ⟨?_, ?_⟩, ?_, cut', ?_, ?_⟩
    · simp only [List.ofFn_succ, old', Fin.cons_zero, Fin.cons_succ, hm]
    · intro t
      cases t using Fin.cases with
      | zero => exact ho
      | succ t => simpa only [Positions.offers, base', old', Fin.cons_succ] using hs.source t
    · intro t u hu
      cases t using Fin.cases with
      | zero => exact hi k ha hb u ⟨z, hz, hu⟩
      | succ t =>
        apply hs.includes t
        simpa only [Positions.offers, base', Fin.cons_succ] using hu
    · intro f h
      rw [List.ofFn_succ]
      refine .cons ha hb ⟨z, hz, h 0⟩ (hf (fun i => f i.succ) ?_)
      intro t
      simpa only [Positions.offers, base', Fin.cons_succ] using h t.succ
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => simpa only [cut', Fin.cons_zero, Fin.cons_succ] using (hcut j).1
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_succ_le_zero _ hij).elim
        | succ j =>
          simpa only [cut', Fin.cons_succ] using hc (Nat.le_of_succ_le_succ hij)
    · intro t
      cases t using Fin.cases with
      | zero =>
        simpa only [base', cut', Fin.cons_zero] using And.intro ha (And.intro hb hz)
      | succ t =>
        obtain ⟨hkt, htb, hrun⟩ := hcut t
        simpa only [base', cut', Fin.cons_succ] using And.intro (ha.trans hkt) (And.intro htb hrun)

end VASS.Ordinary.Raw.Terminal.Retain
