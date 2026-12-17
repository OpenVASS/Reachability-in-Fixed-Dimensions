import Proofs.Upper.PlainSelection.Word

/-! An ordinary record can be passed down when the waiting and
tested ranks sum to at most twice the preceding level. The
constant for the number of tests precedes the two price choices. -/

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

theorem base : ∃ u b, ∀ e c, u ≤ e → b ≤ c → Joint e c 2 := by
  obtain ⟨u,b,h⟩ := affine_base
  obtain ⟨v,a,h'⟩ := Reservation.inherited_base
  refine ⟨u+v,b+a,?_⟩
  intro e c he hc
  constructor
  · intro d L i l X h₀ G A H T x m sc hd hl ho hp hX
    unfold Base at hd
    exact h c (by omega) G A H T x m sc (hd.trans (by decide)) hl ho hp
      ((price.mono (by omega) le_rfl).trans hX)
  intro d L i l X h₀ G A H Z T x m
  exact Reservation.Inherited.raise (h' c (by omega)) (by omega) G A H Z T x m

theorem inheritance (g : ℕ) :
    ∃ e₀, ∀ e f, ∃ c₀, ∀ r c, 3 ≤ r → e₀ ≤ e → c₀ ≤ c →
    Inherited Base e c (r-1) → LongAt After r c f g → Inherited Base e c r := by
  obtain ⟨s,b,hword⟩ := word_step g
  obtain ⟨e₀,down⟩ := inherited_step s
  refine ⟨e₀,?_⟩
  intro e f
  obtain ⟨w,go⟩ := hword e f
  obtain ⟨a,ha⟩ := down w
  refine ⟨a+b,?_⟩
  intro r c hr he hc ih hw d L i l X h G A H T x m
  have ht : WordAt After r c w s := by
    apply go hr (by omega) ih hw
    intro d p V T h
    refine .inr (.inr ⟨h,?_⟩)
    intro l hl
    unfold After at h
    unfold Base
    omega
  apply ha hr he (by omega) _ ht G A H T x m
  intro d p V T h l hl
  unfold Base at h
  unfold After
  omega

theorem into_reserved (s : ℕ) (hrn : Renewal) :
    ∃ g, ∀ e u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c →
    Joint e c (r-1) → LongAt After r c u s → Reservation.LongAt r c f g := by
  obtain ⟨g,hg⟩ := hrn s
  obtain ⟨v,w,hv⟩ := Reservation.restrict_step g
  obtain ⟨t,ht⟩ := Reservation.enlarge_word v
  refine ⟨t,?_⟩
  intro e u
  obtain ⟨f,c₀,hf⟩ := hg e w u
  obtain ⟨f',hf'⟩ := hv e f
  obtain ⟨f'',hf''⟩ := ht f'
  exact ⟨f'',c₀,fun r c hr hc ih hw => hf'' r c (hf' r c hr ih.2 (hf r c hr hc ih hw))⟩

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
