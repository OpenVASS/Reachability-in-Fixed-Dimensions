import Statements.Supply
import Proofs.Upper.Return.Guard
import Proofs.Upper.Gains.OneSide

/-! Auxiliary products are for estimation only. An old run lifts to
the product on C. The separating price now controls every simple
cycle, which bounds each prefix by erasing cycles. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

variable {M X : ℕ} {f : Fin d → ℕ}

theorem Stops.blocks (h : Stops G p C U f M) (hg : Linked G p) (B : ℕ) :
    Blocks (MultiStore.graph G B (units C)) false U f := by
  refine ⟨h.active,h.supported,?_⟩
  rintro w ⟨⟨q,hw⟩,hne,_⟩
  have hq : SameComponent G p (MultiStore.control B (units C) q) := by
    cases hw with
    | nil => contradiction
    | cons ha _ => exact hg _ (MultiStore.edge ha)
  have hs := List.Subset.refl (MultiStore.graph G B (units C))
  have hz := restores_units hs hw
  have ht := h.price _ _ hq (MultiStore.down_walk hs hw)
    (fun i hi => by rw [MultiStore.effect_project];exact hz i hi)
  rwa [cost,MultiStore.effect_project] at ht

theorem Stops.prefix_bound (h : Stops G p C U f M) (hg : Linked G p)
    (hl : G.length ≤ L) (hv : BoundUpdates G V) (hc : C ⊆ S) (hu : U ⊆ S)
    (hi : 0 < f i) (hw : Walk G r w q) (hs : Legal S x w) (hx : ∀ j ∈ S, x j ≤ X)
    (hb : Below C x w B) :
    ∀ u v, w = u ++ v → x i + effect u i ≤
      ((d*(M*X) + storedSize d L B * (d*(M*V)) : ℕ) : ℤ) := by
  have hm : i ∈ S := hu (Classical.byContradiction fun e => hi.ne' (h.supported i e))
  obtain ⟨z,y,_,_,hr,ha,_⟩ := paid hw hv hs 0
  have h₁ := boxes (G := G) (fun j hj => ha j (hc hj)) hb
  obtain ⟨_,t,ht,he⟩ := (MultiStore.correct _ _ _ _ _ _).mp ⟨hr,h₁⟩
  let H := MultiStore.graph G B (units C)
  have hf := h.blocks hg B
  have hd : H.length ≤ storedSize d L B :=
    (MultiStore.length_bound ..).trans
      (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length C)))
  have hh : ∀ a ∈ H, (pairing (signed true f) a.change).natAbs ≤ d*(M*V) :=
    fun a he => pairing_bound (fun j => by rw [signed_abs];exact h.bounded j)
      (hv (MultiStore.project B (units C) a) (MultiStore.edge he))
  have hz : ∀ j ∈ U, (MultiStore.lift B z (units C)).stock j ≤ X := by
    intro j hj
    rw [MultiStore.stock_lift]
    have := hx j (hu hj)
    rw [← ha j (hu hj),stocks] at this
    exact_mod_cast this
  intro u v e
  obtain ⟨a,b,hc',rfl,rfl⟩ := List.map_eq_append_iff.mp (he.trans e)
  rw [hc'] at ht
  obtain ⟨z',hu',hv'⟩ := ht.cut
  have hd' := (stock_le_signed true hi z'.stock).trans ((hf.loss hh hu' hv').trans
    (Nat.add_le_add (hf.endpoint h.bounded hz) (Nat.mul_le_mul_right _ hd)))
  rw [MultiStore.effect_project,← ha i hm,stocks,← MultiStore.stock_lift B z (units C),
    ← hu'.effect_eq]
  exact_mod_cast hd'

end VASS.Ordinary.Travel
