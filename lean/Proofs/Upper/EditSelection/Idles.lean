import Statements.EditSelection
import Proofs.Upper.EditPrices.Theorem
import Proofs.Upper.EditDual.Theorem

/-! Add an empty return for each time and site. At a free site it
allows one unit of idle stock. Elsewhere the column is zero. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}
    {B D : ℕ} {s : Finset ℕ} {P : Rates I J} {F : Flow I}

abbrev Plus (U I : Type) (h : ℕ) := U ⊕ (Fin h × I)

noncomputable def waiting (d : ℕ) (J : Type) (T : ℕ → Finset I) (t : ℕ) (i : I) :
    Lot d I J :=
  ⟨⟨[],∅,⟨0,0⟩,[],Empty.elim⟩,0,
    if i ∈ T t then idle J t i else ⟨t,0,0,0,0⟩⟩

noncomputable def addIdle (G : U → Lot d I J) (T : ℕ → Finset I) (h : ℕ) :
    Plus U I h → Lot d I J :=
  Sum.elim G (fun u => waiting d J T u.1 u.2)

theorem wait_valid (d J k L M) (T : ℕ → Finset I) (i : I) (ht : t < h) :
    (waiting d J T t i).Valid h k L M T := by
  have h₁ : ∀ X : Item I J, X.time = t → X.input = X.output → 0 ≤ X.input →
      (∀ j, j ∉ T t → X.input j = 0) → X.obs = 0 → X.length = 0 →
      Lot.Valid (d := d) ⟨⟨[],∅,⟨0,0⟩,[],Empty.elim⟩,0,X⟩ h k L M T := by
    intro X hx he hp hr hz hl
    refine ⟨hx ▸ ht,⟨by simp,by simp [BoundUpdates],by simp [Limited],
      ⟨⟨.nil _,by simp [Legal],by simp [Restores]⟩,by simp⟩⟩,
      by simp [Query.Small],by simp,by simp [Limited],hp,he ▸ hp,?_,?_,?_,?_⟩
    · simpa only [hx,← he,and_self] using hr
    · simp [he]
    · simp [hz]
    · simp [hl]
  unfold waiting
  split
  · next hi =>
    refine h₁ _ rfl rfl ?_ ?_ rfl rfl
    · intro j
      simp [idle,Pi.single_apply]
      split <;> simp
    · intro j hj
      have hn : j ≠ i := fun e => hj (e ▸ hi)
      simp [idle,hn]
  exact h₁ _ rfl rfl le_rfl (fun _ _ => rfl) rfl rfl

theorem added_valid (hg : ∀ u, (G u).Valid h k L M T) :
    ∀ u, (addIdle G T h u).Valid h k L M T := by
  rintro (u|⟨t,i⟩)
  · exact hg u
  exact wait_valid d J k L M T i t.isLt

theorem added_idles (G : U → Lot d I J) (T : ℕ → Finset I) (h : ℕ) :
    Idles h T (items (addIdle G T h)) := by
  intro t ht i hi
  refine ⟨.inr (⟨t,ht⟩,i),?_⟩
  simp only [items,addIdle,Sum.elim_inr,waiting,if_pos hi]

variable [Fintype I] [Fintype J]

theorem added_resists (hr : ∀ u, (G u).Resists R p z) :
    ∀ u, (addIdle G T h u).Resists R p z := by
  rintro (u|⟨t,i⟩)
  · exact hr u
  intro b
  have he : b.erased.length ≤ b.copiesUsed * 0 := b.length
  exact False.elim (b.positive (List.length_eq_zero_iff.mp (by omega)))

theorem subset_rates [Fintype U] (hh : 0 < h)
    (hplan : PricePlan d k (Fintype.card I + Fintype.card J) 0 L C)
    (hg : ∀ u, (G u).Valid h k L M T) (hp : Monotone p)
    (ho : ∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i)
    (hr : ∀ u, (G u).Resists (power C M) p z) :
    ∃ P : Rates I J, P.Box T (coeff (Fintype.card I) C) ∧
      ∀ u, (G u).item.length ≤ P.value (G u).item := by
  have he := edit_prices h k L M C T (addIdle G T h) p z hh hplan
    (added_valid hg) hp ho (added_resists hr)
  obtain ⟨P,hP,hv⟩ := he.ordered (fun u => (added_valid hg u).time) (added_idles G T h)
  exact ⟨P,hP,fun u => hv (.inl u)⟩

end Edits

end VASS.Ordinary.Travel.Pricing
