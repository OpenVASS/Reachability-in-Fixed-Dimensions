import Statements.Preparation
import Proofs.Upper.ZeroGain.Alternative
import Proofs.Upper.ZeroGain.Auxiliary
import Proofs.Upper.Native.Graph
import Proofs.Upper.Native.Lists
import Proofs.Upper.Rounds.Visits

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel
variable {L D X B V : ℕ} {U : Finset (Fin d)} {i : Fin d}

def gainBound (d L : ℕ) :=
  let N := nativeSize d L L
  let A := connections L L N
  (A+1)*(N*(1+L))+A

def obstruction (d L : ℕ) :=
  let M := priceSize d L L
  d*M + storedSize d L 0 * (d*(M*L))

theorem supply_gain (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (h : ∃ cs, Supply G p ∅ U cs) :
    ∃ g, Walk G p g p ∧ g.length ≤ gainBound d L ∧ ∀ i ∈ U, 1 ≤ effect g i := by
  have hn := native_graphs G L L hl hv
  obtain ⟨cs,hc,hb⟩ := product_gain _ _ _ _ _ _ hn h
  let N := nativeSize d L L
  let A := connections L L N
  have ha : connections L L cs.length ≤ A :=
    Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans hb)
  obtain ⟨g,ht,_⟩ := single_round hl hv hc.1 (A+1)
  refine ⟨g,ht.walk,(length_effort _).trans (ht.price.trans ?_),fun i hi => ?_⟩
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ ((hn.effort hc).trans
      (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans hb)))) ha
  · have := ht.gain (hc.2 i hi)
    omega

theorem gain_or_limit (hw : Run G x w y) (hg : Linked G x.pc)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) (he : ∀ i ∈ U, x.stock i ≤ X) :
    (∃ i ∈ U, Limited G x w i ((X+1)*obstruction d L)) ∨
    ∃ g, Walk G x.pc g x.pc ∧ g.length ≤ gainBound d L ∧ ∀ i ∈ U, 1 ≤ effect g i := by
  rcases zero_alternative G x.pc L L ∅ U hl hv with h | ⟨f,hf⟩
  · exact .inr (supply_gain hl hv h)
  · left
    obtain ⟨i,hi⟩ := hf.active
    have hi' : i ∈ U := Classical.byContradiction fun h => hi.ne' (hf.supported _ h)
    have hx (j) (hj : j ∈ U) : stocks x j ≤ X := Int.ofNat_le.mpr (he j hj)
    have hb : Below ∅ (stocks x) w 0 := by intro _ _ _ j hj;simp at hj
    have h := hf.prefix_bound hg hl hv (Finset.empty_subset _) (Finset.Subset.refl U)
      hi hw.walk (actual hw (fun _ _ => rfl)) hx hb
    refine ⟨i,hi',fun u v z e hu => ?_⟩
    have h' := h u v e
    rw [stocks,← hu.effect_eq] at h'
    refine (Int.ofNat_le.mp h').trans ?_
    dsimp only [obstruction]
    rw [← mul_assoc d _ X,mul_comm _ X,Nat.succ_mul,mul_add]
    omega

end VASS.Ordinary.Raw
