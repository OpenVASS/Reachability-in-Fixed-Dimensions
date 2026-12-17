import Statements.RenewalPrice
import Proofs.Upper.DonorChoices.Theorem

/-! The gap labels and types are finite. Only cardinalities,
never the numerical thresholds, enter the bound on tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds

namespace RR

variable {I : Type} {F : Family I} {D P K X : I → ℕ}

theorem kinds (hd : Within F D) (hp : Within F P) :
    Within F (fun i => Fintype.card (Kind (D i) (P i))) := by
  have hs := (Within.const 2).pow hd
  simpa only [Kind,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] using
    hs.mul ((hd.add (.const 1)).mul (hs.mul (mark_bound hd hp)))

theorem labels (hd : Within F D) (hp : Within F P) :
    Within F (fun i => Fintype.card (GapLabel (D i) (P i))) := by
  have hl : Within F (fun i => Fintype.card (Letter (D i) (P i))) :=
    (Letter.bound hd hp).lower (fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  simpa only [GapLabel,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] using
    ((Within.const 2).pow hl).mul ((Within.const 2).pow (hd.mul (hd.add (.const 2))))

theorem round (hd : Within F D) (hp : Within F P) (hk : Within F K) :
    Within F (fun i => roundSize (D i) (P i) (K i)) := by
  have hl := (labels hd hp).add (.const 1)
  have h := (((Within.const 2).mul (hk.add (.const 1))).add (.const 4)).pow hl
  exact (((Within.const 2).mul h).add (.const 2)).pow (kinds hd hp)

theorem allocations (hd : Within F D) (hp : Within F P) (hk : Within F K) :
    Within F (fun i => allUnits (D i) (P i) (K i)) := by
  have hm := round hd hp hk
  exact hm.mul ((hm.add (.const 1)).pow (kinds hd hp))

theorem tests (s : ℕ) (hd : Within F D) (hp : Within F P) (hk : Within F K) :
    Within F (fun i => donorWidth (D i) (P i) s (allUnits (D i) (P i) (K i))) := by
  have ha := (allocations hd hp hk).add (.const 1)
  have hw := ((hd.add hp).elementary s).add (.const 1)
  exact (mark_bound hd hp).add (ha.mul hw)

end RR

theorem renewal_tests : RenewalTests := by
  intro s
  let I := {p : ℕ × ℕ × ℕ // p.2.2 ≤ p.1}
  let L := fun p : I => p.val.1 + p.val.2.1
  have h := elementary_start L
  have hd : Within (elementaryFamily L) (fun p => p.val.1) := h.lower fun _ => Nat.le_add_right ..
  have hp : Within (elementaryFamily L) (fun p => p.val.2.1) := h.lower fun _ => Nat.le_add_left ..
  have hk : Within (elementaryFamily L) (fun p => p.val.2.2) := hd.lower fun p => p.property
  obtain ⟨g,hg⟩ := RR.tests s hd hp hk
  exact ⟨g,fun d P k h => hg ⟨(d,P,k),h⟩⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
