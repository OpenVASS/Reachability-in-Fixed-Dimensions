import Statements.MergePeaks
import Proofs.Upper.PendingShares.Theorem

/-! Maintain a permutation also for every initial segment.
The two preimages can be chosen independently of the tested
stocks. -/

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

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}
variable {Λ : Finset (Fee d B)} {X' : ℕ} {es' : List (Visit d P)}
variable {vs us fs gs : List (Visit d P)} {k₀ e₀ K₁ K₂ E₁ E₂ E₃ : ℕ}
    {m₁ m₂ u₁ u₂ v₁ v₂ : List (Stock d)} {Ω : Finset (Letter d P)}
variable {bs : List (Visit d P)} {r₀ z₁ z₂ : Stock d}
    {m₀ p₀ q₀ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {r₃ B₀ s₀ M₀ U₁ K₃ A₀ : ℝ} {Z₀ : Reservation d}

namespace Plain

variable {debt : Sponsor d P} {funds : List (Sponsor d P)} {y₁ y₂ : Stock d}
variable {zs ys ts as' bs' : List (Site d)} {Y₀ Y₁ : Site d}

structure MixedList {ι : Type} (u v w : List ι) : Prop where
  perm : w.Perm (u++v)
  cut : ∀ p, p <+: w → ∃ q r, q <+: u ∧ r <+: v ∧ p.Perm (q++r)

namespace MixedList

variable {ι κ : Type} {l₁ l₂ l₃ : List ι}

theorem empty (l : List ι) : MixedList [] l l :=
  ⟨.refl _,fun p h => ⟨[],p,List.nil_prefix,h,.refl _⟩⟩

theorem symm (h : MixedList l₁ l₂ l₃) : MixedList l₂ l₁ l₃ := by
  refine ⟨h.perm.trans List.perm_append_comm,?_⟩
  intro p hp
  obtain ⟨q,r,hq,hr,he⟩ := h.cut p hp
  exact ⟨r,q,hr,hq,he.trans List.perm_append_comm⟩

theorem cons (h : MixedList l₁ l₂ l₃) (i : ι) : MixedList (i::l₁) l₂ (i::l₃) := by
  refine ⟨h.perm.cons i,?_⟩
  intro p hp
  rcases List.prefix_cons_iff.mp hp with rfl|⟨t,rfl,ht⟩
  · exact ⟨[],[],List.nil_prefix,List.nil_prefix,.refl _⟩
  obtain ⟨q,r,hq,hr,he⟩ := h.cut t ht
  exact ⟨i::q,r,List.prefix_cons_iff.mpr (.inr ⟨q,rfl,hq⟩),hr,he.cons i⟩

theorem map (h : MixedList l₁ l₂ l₃) (f : ι → κ) :
    MixedList (l₁.map f) (l₂.map f) (l₃.map f) := by
  refine ⟨by simpa using h.perm.map f,?_⟩
  intro p hp
  rw [List.prefix_iff_eq_take.mp hp,← List.map_take]
  obtain ⟨q,r,hq,hr,he⟩ := h.cut _ (List.take_prefix p.length _)
  exact ⟨_,_,hq.map f,hr.map f,by simpa using he.map f⟩

theorem paid (h : MixedList p q t) (hp : Ledger.Paid T x p) (hq : Ledger.Paid T y q) :
    Ledger.Paid T (x+y) t := by
  intro u hu i hi
  obtain ⟨v,w,hv,hw,he⟩ := h.cut u hu
  rw [he.sum_eq,List.sum_append,Pi.add_apply,Pi.add_apply]
  linarith only [hp _ hv i hi,hq _ hw i hi]

end MixedList

theorem perm_preserves (h : q.Perm p) : Preserves p q :=
  ⟨h.sum_eq,(h.map variation).sum_eq.le⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
