import Statements.FaceSections
import Proofs.Upper.FaceResidual.Theorem

/-! The residual of the two passes is covered by the original
outside allowance. All the other summands are in the same cone. -/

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

namespace Subcones

theorem subset (h : Subcones J cs) (hs : ds ⊆ cs) : Subcones J ds :=
  fun _ hf => h _ (hs hf)

theorem left (h : Subcones J (cs++ds)) : Subcones J cs :=
  h.subset (List.prefix_append _ _).subset

theorem right (h : Subcones J (cs++ds)) : Subcones J ds :=
  h.subset (List.suffix_append _ _).subset

theorem append (h : Subcones J cs) (h' : Subcones J ds) : Subcones J (cs++ds) :=
  fun F hf => (List.mem_append.mp hf).elim (h F) (h' F)

theorem aligned (h : Subcones J cs) (ha : Retain.Aligned cs ds) : Subcones J ds := by
  induction ha with
  | nil => simp [Subcones]
  | cons he _ ih =>
    intro F hF
    rcases List.mem_cons.mp hF with rfl|hh
    · rw [← he.2.2]
      exact h _ List.mem_cons_self
    exact ih (fun E hh => h _ (List.mem_cons_of_mem _ hh)) _ hh

theorem total (h : Subcones J cs) (hv : Visits G A a b cs) : J.admits (moves cs).sum := by
  rw [← pooled_total]
  exact assigned_total h hv.coarsens.2

end Subcones

theorem append_total (hp : J.admits p.sum) (hq : J.admits q.sum) :
    J.admits (p++q).sum := by
  rw [List.sum_append]
  exact hp.add hq

theorem omit_left (h : J.admits p.sum) : Budget J (p++q) q := by
  simpa using (part_budget (p := q) (v := []) h (show J.admits ([] : List (Stock d)).sum
    from .zero _))

theorem omit_right (h : J.admits q.sum) : Budget J (p++q) p := by
  simpa using (part_budget (p := p) (u := []) (show J.admits ([] : List (Stock d)).sum
    from .zero _) h)

theorem section_budget
    (hs : Sections G A T R n K₁ E₁ a b x α cs us es ds f g p q t)
    (hc : Subcones J (cs++us++es)) (hb : Budget J m (moves (cs++us++es))) :
    Budget J m t := by
  have hd := (hc.left.left.aligned hs.aligned).total hs.visits
  have hf := assigned_total hc.left.right hs.supply
  have hg := assigned_total hc.right hs.payment
  have hp := assigned_total hc.left hs.early
  have hq := assigned_total hc.right hs.late
  exact hb.trans (change_budget hs.account (omit_left (append_total
    (append_total (append_total (append_total hd hf) hg) hp) hq)))

theorem section_price (c e : ℕ) : ∃ g, ∀ d n P B,
    elementary c (d+n+columnBound d P) + elementary e (d+n+P+B) ≤
      elementary g (d+n+P+B) := by
  let z (i : ℕ × ℕ × ℕ × ℕ) := i.1+i.2.1+i.2.2.1+i.2.2.2
  have h := elementary_start z
  have hd : Bounds.Within (elementaryFamily z) Prod.fst := h.lower (by intro i;unfold z;omega)
  have hn : Bounds.Within (elementaryFamily z) (fun i => i.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hp : Bounds.Within (elementaryFamily z) (fun i => i.2.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hx := (budget_bound hd hp).lower
    (fun i => (rows_large i.1 i.2.2.1).trans (Nat.le_add_left ..))
  obtain ⟨g,hg⟩ := (((hd.add hn).add hx).elementary c).add (h.elementary e)
  exact ⟨g,fun d n P B => hg (d,n,P,B)⟩

end VASS.Ordinary.Raw.Terminal.Redemption
