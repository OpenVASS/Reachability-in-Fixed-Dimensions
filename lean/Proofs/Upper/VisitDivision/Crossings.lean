import Statements.VisitDivision
import Proofs.Upper.CutOffers.Theorem

/-! At a budget crossing isolate the first movement that
crosses it. Together the preceding piece and this movement
cost a full unit of the budget. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}

inductive Division (T : Finset (Fin d)) (α : ℝ) : List (Stock d) → ℕ → Prop
  | nil : Division T α [] 0
  | cons {u v n} : u ≠ [] → ShortPiece T α u → Division T α v n →
      Division T α (u++v) (n+1)

namespace Division

theorem add (hu : ShortPiece T α u) (hv : Division T α v n) :
    ∃ k ≤ n+1, Division T α (u++v) k := by
  by_cases he : u = []
  · subst u
    exact ⟨n,Nat.le_succ _,hv⟩
  exact ⟨_,le_rfl,.cons he hu hv⟩

theorem one (hu : travel T u ≤ α) : ∃ k ≤ 1, Division T α u k := by
  simpa using add (Or.inl hu : ShortPiece T α u) .nil

theorem divide (hα : 0 ≤ α) (hL : travel T p ≤ (L:ℝ)*α) :
    ∃ k ≤ 2*L+1, Division T α p k := by
  induction L generalizing p with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hL
    exact one (hL.trans hα)
  | succ L ih =>
    by_cases h : travel T p ≤ α
    · obtain ⟨k,hk,ht⟩ := one h
      exact ⟨k,by omega,ht⟩
    obtain ⟨u,s,v,rfl,hu,hv⟩ := Ledger.pivot (K := 1) hα
      (by rwa [one_mul,← not_le])
    rw [one_mul] at hu hv
    rw [show u++s::v = (u++[s])++v by simp,travel_append,Nat.cast_succ,add_mul,one_mul] at hL
    obtain ⟨k,hk,ht⟩ := ih (p := v) (by linarith)
    have hs : Division T α (s::v) (k+1) :=
      .cons (u := [s]) (by simp) (.inr ⟨_,rfl⟩) ht
    obtain ⟨n,hn,he⟩ := add (.inl hu) hs
    exact ⟨_,by omega,he⟩

end Division

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
