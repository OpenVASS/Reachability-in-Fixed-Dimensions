import Proofs.Upper.FLInventory.Theorem
import Proofs.Upper.ReturnPrices.Options

/-! FL Section 2. The old words have fixed coordinate signs.
Apply the inventory encoding to their integral charge rows using the
small graph at the specified position. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Travel.Pricing Linear Linear.Ordered Linear.Ledger Linear.Grouping Retain Matrix
open scoped Classical

variable {d D n P r : ℕ} {S : Positions d n P} {t : Fin n} {G w : List (Arc d)}
    {y : List (Arc (d+1))} {T R : Finset (Fin d)}

abbrev Tests (d P : ℕ) := (Fin d ⊕ Fin d) ⊕ Fee d P

def querySize (d P D : ℕ) := pricedSize d P D + Fintype.card (Fee d P) + 1

noncomputable def short (S : Positions d n P) (G : List (Arc d)) :=
  { S with graph := G }

noncomputable def charged (S : Positions d n P) (G : List (Arc d)) (t : Fin n)
    (w : List (Arc d)) : Query (d+1) (Tests d P) :=
  Inventory.encode ((short S G).query t w) (feeMap S.letter (S.old t))

def axis (i : Fin d) : Arc (d+1) → ℤ :=
  Inventory.lift (fun e => e.change i)

theorem small_accepts (hG : G ⊆ S.graph) (ha : (short S G).accepts t w) :
    S.accepts t w :=
  ⟨⟨ha.1.trace.mono hG, ha.1.legal, ha.1.zero⟩, ha.2⟩

theorem charge_nonneg (hv : S.Valid) (hG : G ⊆ S.graph)
    (ha : (short S G).accepts t w) (j : Fee d P) :
    0 ≤ Pricing.reading (feeMap S.letter (S.old t) j) w := by
  have h := hv.includes _ _ (small_accepts hG ha).offer
  have hnn : 0 ≤ spent S.letter [liftRow (effect w)] := spent_nonneg (by simpa using h)
  have hi := hnn j
  rw [← feeMap_eq S.letter (small_accepts hG ha).2] at hi
  change (0 : ℝ) ≤ (Pricing.reading (feeMap S.letter (S.old t) j) w : ℝ) at hi
  exact_mod_cast hi

theorem charged_ready (hv : S.Valid) (hg : BoundUpdates S.graph D)
    (hG : G ⊆ S.graph) (hl : G.length ≤ D) (ha : (short S G).accepts t w) :
    (charged S G t w).Ready (querySize d P D) := by
  have hu : BoundUpdates G D := fun e he => hg e (hG he)
  have h₀ := query_ready (S := short S G) hl hu
    (show D ≤ pricedSize d P D by unfold pricedSize; omega) ha
  exact Inventory.encode_ready h₀ (feeMap_limited hu S.letter (S.old t))
    (charge_nonneg hv hG ha)

theorem axis_limited (hg : BoundUpdates S.graph D) (hG : G ⊆ S.graph) :
    Pricing.Limited (charged S G t w).graph axis D :=
  Inventory.lift_limited (Q := (short S G).query t w)
    (E := feeMap S.letter (S.old t)) (fun i e => e.change i) (fun _ e he => hg e (hG he) _)

theorem axis_read (y : List (Arc (d+1))) :
    readings axis y = liftRow (effect (Inventory.erase y)) := by
  funext i
  simp only [readings, axis, Inventory.reading_lift]
  rfl

theorem axis_word (S : Positions d n P) (G : List (Arc d)) (t : Fin n) (w : List (Arc d)) :
    readings axis (charged S G t w).word = liftRow (effect w) := by
  rw [axis_read, charged, Inventory.erase_word]
  rfl

theorem charged_substitute (hv : S.Valid) (hG : G ⊆ S.graph)
    (ha : (short S G).accepts t w) (hy : (charged S G t w).substitute r y) :
    let u := Inventory.erase y
    S.accepts t u ∧ u.length ≤ r * w.length ∧
      ∀ j, spent S.letter [liftRow (effect u)] j ≤ r * spent S.letter [liftRow (effect w)] j := by
  obtain ⟨hu, hb⟩ := Inventory.decode_substitute
    (Q := (short S G).query t w) (E := feeMap S.letter (S.old t)) (charge_nonneg hv hG ha) hy
  have hacc := small_accepts hG (Retain.accepts_iff.mp hu.1)
  refine ⟨hacc, hu.length, ?_⟩
  intro j
  rw [← feeMap_eq _ hacc.2, ← feeMap_eq _ (small_accepts hG ha).2]
  unfold readings
  exact_mod_cast hb j

end VASS.Ordinary.Raw.Terminal.Redemption.FL
