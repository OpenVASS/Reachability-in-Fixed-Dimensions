import Proofs.Upper.FaceCut.Merge

/-! A proper split of a separated list can be realized by two
disjoint visit intervals with consecutive endpoints. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem Apart.cut (h : Apart G C a b p) (he : p=q++r) (hq : q ≠ []) (hr : r ≠ []) :
    ∃ j, a ≤ j ∧ j < b ∧ OfferedList G C a j q ∧ OfferedList G C (j+1) b r := by
  induction h generalizing q with
  | nil =>
    have := List.append_eq_nil_iff.mp he.symm
    exact (hq this.1).elim
  | last =>
    have hlen := congrArg List.length he
    rw [List.length_append,List.length_singleton] at hlen
    have := List.length_pos_of_ne_nil hq
    have := List.length_pos_of_ne_nil hr
    omega
  | @step a b k v t ha hb hv ht ih =>
    cases q with
    | nil => contradiction
    | cons w q =>
      obtain ⟨rfl,hq'⟩ := List.cons.inj he
      by_cases hh : q=[]
      · subst q
        change t = r at hq'
        subst t
        exact ⟨k,ha,hb,.cons ha le_rfl hv (.nil le_rfl),ht.offers⟩
      obtain ⟨j,hj,hjb,hu,hw⟩ := ih hq' hh
      exact ⟨j,by omega,hjb,.cons ha (by omega) hv (hu.sub (Nat.le_succ _) le_rfl),hw⟩

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
