import Statements.FaceCut
import Proofs.Upper.VisitSlices.Slice
import Proofs.Upper.RetainStock.Pay

/-! Each nonempty group at one position can be replaced by its total.
The old run determines the private marking uniquely. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

inductive Apart (G : List (Arc d)) (C : Chunk d) :
    ℕ → ℕ → List (Stock d) → Prop
  | nil {a b} : a ≤ b → Apart G C a b []
  | last {a b k v} : a ≤ k → k ≤ b → OfferedAt G C k v → Apart G C a b [v]
  | step {a b k v q} : a ≤ k → k < b → OfferedAt G C k v →
      Apart G C (k+1) b q → Apart G C a b (v::q)

theorem merge_at (h : OfferedList G C k k p) (hne : p ≠ []) :
    OfferedAt G C k p.sum := by
  obtain ⟨v,q,rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨i,hi,hj,x,hx,_⟩ := h.mem List.mem_cons_self
  obtain rfl := hi.antisymm hj
  refine ⟨x,hx,h.aggregate.trans ?_⟩
  rintro z ⟨j,hl,hr,y,hy,hz⟩
  obtain rfl := hl.antisymm hr
  obtain rfl := hx.unique hy
  exact hz

theorem Apart.lower (h : Apart G C a b p) (hl : j ≤ a) : Apart G C j b p := by
  cases h with
  | nil ha => exact .nil (hl.trans ha)
  | last ha hb hv => exact .last (hl.trans ha) hb hv
  | step ha hb hv ht => exact .step (hl.trans ha) hb hv ht

theorem Apart.offers (h : Apart G C a b p) : OfferedList G C a b p := by
  induction h with
  | nil ha => exact .nil ha
  | last ha hb hv => exact .cons ha hb hv (.nil hb)
  | step ha hb hv _ ih => exact .cons ha hb.le hv (ih.sub (Nat.le_succ _) le_rfl)

theorem make_apart (h : OfferedList G C a b p) (ha : a ≤ b) :
    ∃ q, Coarsens p q ∧ Apart G C a b q := by
  induction n : b-a using Nat.strong_induction_on generalizing a p with
  | h n ih =>
    by_cases he : a=b
    · subst a
      by_cases hp : p=[]
      · subst p
        exact ⟨[],.nil,.nil le_rfl⟩
      exact ⟨_,.single _,.last le_rfl le_rfl (merge_at h hp)⟩
    have hab : a < b := by omega
    obtain ⟨u,v,rfl,hu,hv⟩ := h.divide le_rfl hab
    obtain ⟨q,hq,ht⟩ := ih (b-(a+1)) (by omega) hv hab rfl
    by_cases hh : u=[]
    · subst u
      exact ⟨q,hq,ht.lower (Nat.le_succ _)⟩
    exact ⟨_,.cons hq,.step le_rfl hab (merge_at hu hh) ht⟩

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
