import Proofs.Upper.VisitDivision.Pieces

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

theorem visit_division : VisitDivision := by
  intro d P a b L G A T cs α hv hp hc hα ht
  induction hv with
  | nil => exact ⟨[],.nil _,.nil,rfl,by simp,.nil,by simp⟩
  | @cons F b cs hf _ ih =>
    rw [moves_cons] at ht
    obtain ⟨ds,hd,hpo,hm,hl,hb,hh⟩ := ih hp.drop
      (fun _ he => hc _ (List.mem_cons_of_mem _ he)) (last_travel ht)
    obtain ⟨k,hk,hk'⟩ := Division.divide hα (first_travel ht)
    obtain ⟨us,hu,hp',hmu,hnu,hall⟩ := hk'.visits hf (hp _ List.mem_cons_self) le_rfl
      (hc _ List.mem_cons_self) (budget_iff.mpr le_rfl)
    refine ⟨us++ds,hu.append hd,hp'.append hpo,?_,?_,
      .cons (fun _ he => (hall _ he).1) hb,?_⟩
    · rw [moves_append,hmu,hm,moves_cons]
    · rw [List.length_append,hnu,List.length_cons,Nat.succ_mul]
      omega
    intro E he
    rcases List.mem_append.mp he with he|he
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hall E he
      exact ⟨h₂,h₃,F,List.mem_cons_self,h₁.symm,h₄⟩
    obtain ⟨h₁,h₂,Y,hY,hy⟩ := hh _ he
    exact ⟨h₁,h₂,Y,List.mem_cons_of_mem F hY,hy⟩

theorem division_qualifies
    (h : ∀ E ∈ fs, ∃ F ∈ cs, F.letter = E.letter ∧ Budget F.letter F.moves E.moves)
    (hq : ∀ F ∈ cs, ∃ Y ∈ ds, Qualifies V x F Y) :
    ∀ E ∈ fs, ∃ Y ∈ ds, Qualifies V x E Y := by
  intro E he
  obtain ⟨F,hF,hl,hb⟩ := h E he
  obtain ⟨Y,hY,hy⟩ := hq F hF
  exact ⟨Y,hY,(Qualifies.of_budget hl (by rwa [← hl])).trans hy⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
