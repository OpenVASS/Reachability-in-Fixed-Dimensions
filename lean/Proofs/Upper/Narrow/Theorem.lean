import Proofs.Upper.Narrow.Store
import Proofs.Upper.Narrow.Bounds
import Proofs.Upper.Narrow.Port
import Proofs.Upper.Variation.Theorem

namespace VASS.Ordinary.Raw.Reward

open Chain Bounds Narrow

theorem narrow_test : NarrowTest := by
  intro a e t
  obtain ⟨p,q,hs⟩ := Narrow.slots
  obtain ⟨c,hc⟩ := Narrow.route
  obtain ⟨u,w,hu⟩ := Narrow.data p q
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨z,hz⟩ := (((h.elementary a).elementary c).add (.const w)).add (.const 6)
  refine ⟨z,?_⟩
  intro d J L π i j k σ _ hd hj hk _ _ hS hn D r
  refine ⟨∅,by simp,?_⟩
  intro B R hB hD _ _ _ hw
  change room J i j < 2^(B+1) at hw
  let A := elementary a L
  let K := elementary c A
  have hA : L ≤ A := (Nat.le_add_right ..).trans (elementary_ge ..)
  have hK : A ≤ K := (Nat.le_add_right ..).trans (elementary_ge ..)
  have he : K+w+6 ≤ D := hz L
  let V := Narrow.width A (2^(B+1))
  let M := Narrow.cap A B
  let X := B^u+B
  obtain ⟨hM,hsize,hrows⟩ := hu A B (by omega) (by omega)
  have hv := Narrow.stock (hd.trans hA) (hj.mono hA) hS hw.le
  obtain ⟨U,hroute,⟨Z,hsub⟩⟩ := hc J i A V (hd.trans hA) (hj.mono hA) hS.two.2.1.1 hv
  have h' : (V+1)*K ≤ M :=
    (Nat.mul_le_mul_left _ (show K ≤ B by omega)).trans (Nat.le_add_right ..)
  have hAM : A ≤ M := (show A ≤ B by omega).trans (Nat.le_add_left ..)
  have hπ : π.Small M :=
    ⟨fun i => (hS.small.1 i).trans hAM,fun p => (hS.small.2 p).trans hAM⟩
  obtain ⟨C,hC,_⟩ := hS.chart
  have hpt := Narrow.stored_pointed hsub hS.proper hπ hS.unit hn.1 hC
    (hroute.1.length.trans h') (fun _ e i => (hroute.1.updates _ e i).trans hAM)
  have ht := hs J U X R A _ K (by unfold X;omega) (by unfold X;omega)
    (hAM.trans hM) (h'.trans hM) hk hroute (hpt.mono hsize)
  exact (ht.enlarge ((Nat.mul_le_mul_right _ (show K ≤ B by omega)).trans
    (hrows.trans (Nat.pow_le_pow_right (by omega) (by omega))))).realizes (J := J)

theorem FactorTest.restrict {P Q : ℕ → ℕ → ℕ → ℕ → Prop} {a e t : ℕ}
    (h : FactorTest P a e t) (hm : ∀ r w B R, Q r w B R → P r w B R) :
    FactorTest Q a e t := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro d J L π i j k σ hL hd hj hk hs hr hS hg
  obtain ⟨g,hg,hg'⟩ := hc J L π i j k σ hL hd hj hk hs hr hS hg
  exact ⟨g,hg,fun B R hb hD hR hgap hp hu => hg' B R hb hD hR hgap hp (hm _ _ _ _ hu)⟩

theorem wide_implication : WideImplication := by
  obtain ⟨a,e₀,ha⟩ := unequal_implication
  refine ⟨a,e₀,?_⟩
  intro e t he
  rw [← ha e t he]
  constructor
  · intro h
    apply ((narrow_test a e t).combine h).restrict
    rintro _ _ _ _ (h|h)
    · exact .inr h
    · exact .inl h.2
  · exact fun h => h.restrict fun _ _ _ _ hw => .inl hw

end VASS.Ordinary.Raw.Reward
