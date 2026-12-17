import Proofs.Upper.SuffixPayment.Add

/-! At unchanged tested rank every exchange agrees on the
original tests. Insert the return at the donor's own visit. -/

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

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

namespace Payment

theorem single (he : ((deposit T F).part α).Settles V R p q)
    (hsub : R ⊆ T) (hr : rankOn V R = rankOn V T) : Payment T [F] α p q := by
  obtain ⟨f,g,u,v,h,h₁,h₂,_⟩ := he
  have ex : Exchanges V T (f++u) (g++v) := h.free.append (h.limited.lift ((rank_iff hsub).mp hr))
  change Budget F.letter (scaled α F.moves) (f++u) at h₁
  change ∀ z ∈ g++v, F.letter.admits z at h₂
  let z := (scaled α F.moves).sum - (f++u).sum
  have ha : PayAt T α F ((g++v)++[z]).sum := by
    rw [List.sum_append,List.sum_singleton]
    refine ⟨Conic.add (sum_admitted h₂) h₁.1,?_⟩
    intro i hi
    rw [Pi.add_apply,show z = (scaled α F.moves).sum - (f++u).sum from rfl,Pi.sub_apply,sum_scaled,(ex.on_tests hi).1,
        add_sub_cancel]
    rfl
  refine ⟨_,.cons ha .nil,?_⟩
  simp only [moves_cons,moves_nil,List.append_nil]
  apply ((Preserves.refl _).append h₁.2).trans
  apply Preserves.trans _ ((Preserves.refl q).append (Preserves.single _))
  simpa only [List.append_assoc] using h.balance.append (Preserves.refl [z])

theorem right (he : Payment T cs α p q) (hv : Visits G A a b ds) (hα : 0 ≤ α) :
    Payment T (cs++ds) α p q := by
  obtain ⟨u,hu,he⟩ := he
  obtain ⟨v,hv,ha⟩ := PayAt.original hv T hα
  refine ⟨u++v,?_,?_⟩
  · clear he
    induction hu with
    | nil => exact hv
    | cons h _ ih => exact .cons h ih
  simpa only [moves_append,scaled,List.map_append,List.append_assoc] using he.append ha

theorem shift (p u v : List (Stock d)) :
    Preserves (p++(u++v)) ((p++v)++u) := by
  simpa only [List.append_nil,List.append_assoc] using interchange p u v []

theorem left (he : Payment T cs α p q) (hv : Visits G A a b ds) (hα : 0 ≤ α) :
    Payment T (ds++cs) α p q := by
  obtain ⟨u,hu,he⟩ := he
  obtain ⟨v,ht,ha⟩ := PayAt.original hv T hα
  refine ⟨v++u,?_,?_⟩
  · clear ha hv
    induction ht with
    | nil => exact hu
    | cons h _ ih => exact .cons h ih
  simpa only [moves_append,scaled,List.map_append,List.append_assoc] using
    (shift p _ _).trans ((he.append ha).trans (by
      simpa only [List.append_assoc] using shift q u v : Preserves ((q++u)++v) (q++(v++u))))

theorem extend (hv : Visits G A a b cs) (hF : F ∈ cs) (hα : 0 ≤ α)
    (he : Payment T [F] α p q) : Payment T cs α p q := by
  obtain ⟨bs,es,rfl⟩ := List.append_of_mem hF
  obtain ⟨i,hbs,hrest⟩ := hv.divide
  exact (he.right hrest.bounds.2.2 hα).left hbs hα

end Payment

theorem suffix_payment : SuffixPayment := by
  refine ⟨?_,?_,?_⟩
  · intro d P a b G A V T R cs F α p q hv hF hα hr he hs
    exact Payment.extend hv hF hα (Payment.single hs hr he)
  · intro d P T cs α β p q p' q' hα hβ h h'
    exact h.append h' hα hβ
  · intro d P a b G A T cs α p q x hv hα hα' h hp hq
    exact h.finish hv hα hα' hp hq

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
