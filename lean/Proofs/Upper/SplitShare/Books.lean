import Proofs.Upper.SplitShare.Portion

/-! Free and limited transactions can be regrouped separately.
The cost limit and the two fractions of the deposit add. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

theorem swap_books (p q f g u v : List (Stock d)) :
    Preserves ((p++q)++((f++g)++(u++v))) ((p++(f++u))++(q++(g++v))) := by
  constructor
  · simp only [List.sum_append]
    ac_rfl
  simp only [expense_append]
  exact le_of_eq (by ac_rfl)

theorem unswap_books (p q f g u v : List (Stock d)) :
    Preserves ((p++(f++u))++(q++(g++v))) ((p++q)++((f++g)++(u++v))) := by
  constructor
  · simp only [List.sum_append]
    ac_rfl
  simp only [expense_append]
  exact le_of_eq (by ac_rfl)

theorem Receipt.append (h : Receipt V D T p q f g u v)
    (h' : Receipt V D T p' q' f' g' u' v') :
    Receipt V D T (p++p') (q++q') (f++f') (g++g') (u++u') (v++v') :=
  ⟨h.subset,h.free.append h'.free,h.limited.append h'.limited,
    (swap_books ..).trans ((h.balance.append h'.balance).trans (unswap_books ..))⟩

namespace Reservation

theorem Settles.merge (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : (Z.part α).Settles V T p q) (h' : (Z.part β).Settles V T p' q') :
    (Z.part (α+β)).Settles V T (p++p') (q++q') := by
  obtain ⟨f,g,u,v,he,hf,hg,hu⟩ := h
  obtain ⟨f',g',u',v',he',hf',hg',hu'⟩ := h'
  refine ⟨_,_,_,_,he.append he',?_,?_,?_⟩
  · have h := add_grants (p := Z.deposit) (I := Z.cone) hα hβ hf hf'
    rw [budget_iff] at h ⊢
    refine le_trans (le_of_eq ?_) h
    simp only [part,spent_append]
    ac_rfl
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (h|h)|(h|h)
    · exact hg z (List.mem_append_left _ h)
    · exact hg' z (List.mem_append_left _ h)
    · exact hg z (List.mem_append_right _ h)
    exact hg' z (List.mem_append_right _ h)
  simp only [part,travel_append,add_mul] at hu hu' ⊢
  linarith only [hu,hu']

theorem Settles.transfer (he : Preserves p q) (hs : Z.Settles V T q t) :
    Z.Settles V T p t := by
  obtain ⟨f,g,u,v,h,h₁,h₂,h₃⟩ := hs
  exact ⟨f,g,u,v,{ h with balance := (he.append (.refl _)).trans h.balance },h₁,h₂,h₃⟩

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
