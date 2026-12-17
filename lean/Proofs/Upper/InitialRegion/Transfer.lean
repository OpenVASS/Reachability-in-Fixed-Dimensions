import Statements.InitialRegion
import Proofs.Upper.ScheduledRenewal.Theorem

/-! Both retention and filling the cuts decrease the allowance
in each letter. Keep the original donors for the new pieces. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}

def Supplied (V : Space d) (x : Stock d) (funds : List (Sponsor d P))
    (cs : List (Visit d P)) :=
  ∀ F ∈ cs, ∃ Y ∈ funds, Qualifies V x F Y.visit

namespace Supplied

theorem change (h : Supplied V x funds cs)
    (hh : ∀ E ∈ ds, ∃ F ∈ cs, F.letter = E.letter ∧ Budget F.letter F.moves E.moves) :
    Supplied V x funds ds := by
  intro E he
  obtain ⟨F,hF,h₁,h₂⟩ := hh E he
  obtain ⟨A,hA,ha⟩ := h F hF
  rw [h₁] at h₂
  exact ⟨_,hA,(Qualifies.of_budget h₁ h₂).trans ha⟩

theorem aligned (h : Supplied V x funds cs)
    (ha : Retain.Aligned cs ds)
    (hb : List.Forall₂ (fun F E => Budget F.letter F.moves E.moves) cs ds) :
    Supplied V x funds ds := by
  apply h.change
  clear h
  induction ha with
  | nil => simp
  | @cons F E cs ds hg _ ih =>
    cases hb with
    | cons hh ht =>
      intro Y hY
      rcases List.mem_cons.mp hY with rfl|hy
      · exact ⟨_,List.mem_cons_self,hg.2.2,hh⟩
      obtain ⟨Z,hz,h⟩ := ih ht Y hy
      exact ⟨_,List.mem_cons_of_mem _ hz,h⟩

theorem kept (h : Supplied V x funds cs) (hh : List.Forall₂ (Kept T K) cs ds) :
    Supplied V x funds ds :=
  h.aligned (hh.imp (fun _ _ h => ⟨h.first,h.last,h.letter⟩))
    (hh.imp (fun _ _ h => h.budget))

end Supplied

theorem align_trans (h : Retain.Aligned cs ds) (h' : Retain.Aligned ds fs) :
    Retain.Aligned cs fs := by
  induction h generalizing fs with
  | nil =>
    cases h'
    exact .nil
  | cons h _ ih =>
    cases h' with
    | cons h' ht =>
      exact .cons ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩ (ih ht)

theorem coarsen_changes (h : Changes T cs ds p) (ha : Retain.Aligned ds fs)
    (he : Coarsens (moves ds) (moves fs)) : Changes T cs fs p :=
  ⟨align_trans h.fixed ha,h.debts,h.signs,h.account.trans (he.preserves.append (.refl _))⟩

theorem LetterBlocks.mono (h : LetterBlocks n cs) (hn : n ≤ N) : LetterBlocks N cs := by
  induction hn with
  | refl => exact h
  | step _ ih =>
    exact LetterBlocks.cons (I := (Finset.univ : Letter d P)) (cs := []) (by simp) ih

theorem travel_all (T : Finset (Fin d)) (p : List (Stock d)) :
    travel T p ≤ travel Finset.univ p :=
  mass_mono (Finset.subset_univ _) (fun _ _ => expense_nonneg _ _)

theorem roof_of_travel (h : mass T x + travel Finset.univ p ≤ U) : Roof T x p U := by
  rintro u ⟨v,rfl⟩
  rw [mass_add]
  refine (add_le_add le_rfl ?_).trans h
  exact (mass_le (fun i _ => (le_abs_self (u.sum i)).trans (Ledger.abs_sum u i))).trans
    (first_travel (travel_all T (u++v)))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
