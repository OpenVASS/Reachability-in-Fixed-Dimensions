import Proofs.Upper.OuterLetters.End
import Proofs.Upper.OuterLetters.Cross

/-! Reduce a whole sweep to its last chunk. The exceptional chunk has the same
projected rank for the graph and the common space, with three silent dimensions. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

open Scales

theorem late_or_request (a₀ : ℕ) : ∃ c, a₀ ≤ c ∧ ∀ {d : ℕ} (G : List (Arc d)) (H : Space d)
    (J W : Finset (Fin d)) (x y : Config d) (w : List (Arc d)) (t : List (Chunk d))
    (L P B U : ℕ) (R : ℕ → ℕ) (p q r k : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    dimension H ≤ r+4 → Responsive J H → Sweep G (R p) (R q) U W x w y t →
    Fresh.Along G x w H L → Directions H J B t → Alphabet G P →
    2 ≤ r → 1 ≤ k → Monotone R →
    ∀ C ∈ t, (t.getLast? = some C ∧ Late G H J C P B r k L (R p) (R q) U ∧
      ¬Settled G J C c r k L (R p) (R q) U) ∨
    Request d p q (StockPath.contactCost d)
      (fun x y => Scales.Part G J C (selectionCost c r k (L+R p+U))
        (Scales.budget c r k L R x) (R y)) := by
  obtain ⟨a,ha⟩ := pick
  obtain ⟨b,hb⟩ := covered
  obtain ⟨f,hf⟩ := selection_part
  refine ⟨a+b+f+a₀,by omega,?_⟩
  intro d G H J W x y w t L P B U R p q r k hd hl hv hg hh hj hs hu hm hp hr hk hR C hc
  apply or_iff_not_imp_left.mpr
  intro hn
  have hgood := (hs.parts _ hc).1
  have hs' : CoversClosed G H := fun _ _ h => hg (closed_space h)
  have relax (z n : ℕ) (hz : z ≤ a+b+f+a₀) :
      selectionCost z r k n ≤ selectionCost (a+b+f+a₀) r k n :=
    selectionCost.mono hz le_rfl le_rfl le_rfl
  by_cases sel : Selectable H J G.length r k C
  · apply (ha G H J C L U R p q r k hd hl hv hs' hgood hr hk sel hR).map le_rfl
    intro i j h
    exact h.relax (relax a _ (by omega)) (relax a _ (by omega)) le_rfl
  have ha' : 2 < dimension (silentSpace H C.waiting) :=
    lt_of_not_ge fun e => sel (.inl (.inr e))
  have hb' : r < rankOn H C.waiting :=
    lt_of_not_ge fun e => sel (.inr (.inl e))
  have he := rank_sum H C.waiting
  have h₁ : rankOn H C.waiting = r+1 := by omega
  have h₂ : k < G.length+d+1 :=
    lt_of_not_ge fun e => sel (.inr (.inr ⟨h₁.le,e⟩))
  have h₃ : Responsive C.waiting H := fun i hi => hj i (hm.sets C hc hi)
  have h₄ : Scales.Part G J C (selectionCost (a+b+f+a₀) r k (L+R p+U))
      (Scales.budget (a+b+f+a₀) r k L R p) (R q) := by
    by_cases h : rankOn (cycleSpace G) C.waiting ≤ r
    · obtain ⟨v,hv'⟩ := hf G C L _ _ _ r k hd hl hv hgood hr hk (.inl h)
      have ht : Scales.Part G J C (selectionCost f r k (L+R p+U))
          (selectionCost f r k (L+R p)) (R q) :=
        ⟨v,licensed_stops _ _ _ _ _ _ _ hgood (.inl hv'.access),hv'.count,
          fun i _ => hv'.paid i (Finset.mem_univ _),hv'.finish⟩
      exact ht.relax (relax f _ (by omega)) (relax f _ (by omega)) le_rfl
    have hle := rankOn_le hg C.waiting
    by_cases good : C.after ≠ ∅ ∨ Crosses G H C r (R p+L) (R q)
    · have ht := hb G H J C r k L _ _ _ hd hl hv hg hgood h₃ hr hk h₁.le good
      exact (settled_part ht).relax (relax b _ (by omega)) (relax b _ (by omega)) le_rfl
    have hlast := not_not.mp (fun h' => good (.inl h'))
    apply settled_part
    by_contra h'
    apply hn
    exact ⟨last_of_empty hs hc hlast,⟨hgood,hlast,hm.sets _ hc,level_at hs hu C hc,
      by omega,fun he' => sel (.inl (.inl he')),h₁,by omega,h₂,hm.support _ hc,hm.signs _ hc,
      hp,fun he' => good (.inr he')⟩,h'⟩
  exact fixed h₄ (shrinks _ _ _ _ (Scales.budget_mono _ _ _ _ hR) hR)

theorem late_or_each (a₀ : ℕ) : ∃ c, a₀ ≤ c ∧ ∀ {d : ℕ} (G : List (Arc d)) (H : Space d)
    (J W : Finset (Fin d)) (x y : Config d) (w : List (Arc d)) (t : List (Chunk d))
    (L P B U : ℕ) (R : ℕ → ℕ) (p q r k : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    dimension H ≤ r+4 → Responsive J H → Sweep G (R p) (R q) U W x w y t →
    Fresh.Along G x w H L → Directions H J B t → Alphabet G P →
    2 ≤ r → 1 ≤ k → Monotone R →
    OpenEnd G H J t P B c r k L (R p) (R q) U ∨
    Each G J t (selectionCost c r k (L+R p+U)) (Scales.budget c r k L R) R p q
      (StockPath.contactCost d) := by
  obtain ⟨c,hc,ht⟩ := late_or_request a₀
  refine ⟨c,hc,?_⟩
  intro d G H J W x y w t L P B U R p q r k hd hl hv hg hh hj hs hu hm hp hr hk hR
  apply or_iff_not_imp_left.mpr
  intro hn C hC
  exact (ht G H J W x y w t L P B U R p q r k hd hl hv hg hh hj hs hu hm hp hr hk hR C hC).resolve_left
    (fun he => hn ⟨C,he⟩)

end VASS.Ordinary.Raw.Terminal.Outer
