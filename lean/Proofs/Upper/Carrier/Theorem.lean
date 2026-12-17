import Proofs.Upper.Carrier.Splice
import Proofs.Upper.Carrier.Drift

namespace VASS.Ordinary.Raw.Carrier

open Rounding
variable {d k p q M N B a b L : ℕ} {G T W w u v c : List (Arc d)}
    {i j : Fin d} {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {f : Bool}

theorem cushion (hu : Safe true i u M) (hv : Safe false i v N) (hm : M ≤ B) (hn : N ≤ B) :
    Cushioned i (u ++ v) B := by
  intro s t e
  rcases List.append_eq_append_iff.mp e with ⟨w,rfl,h⟩|⟨w,h,rfl⟩
  · exact .inr (le_trans (show effect t i ≤ (N : ℤ) from hv _ _ h) (Int.ofNat_le.mpr hn))
  · exact .inl (le_trans (neg_le_neg (Int.ofNat_le.mpr hm)) (hu _ _ h))

theorem budget (ht : T.length ≤ half k) (hs : single C ≤ k) (S : Finset I) :
    (T.length + ∑ t ∈ S, (C t).length)*k ≤ carrierBound k := by
  have h : ∑ t ∈ S, (C t).length ≤ single C :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact (Nat.mul_le_mul_right k (Nat.add_le_add ht (h.trans hs))).trans (Nat.le_add_left ..)

theorem produce (ht : Tour G p T) (hv : BoundUpdates G k) (hb : T.length ≤ half k)
    (hc : ∀ t, SimpleCycle G (C t)) (hs : single C ≤ k) (i : Fin d) (n : I → ℕ) :
    ∃ w, Walk G p w p ∧ w.length = (T ++ T).length + total C n ∧
      (∀ j, effect w j = effect (T ++ T) j + volume C n j) ∧ Cushioned i w (carrierBound k) := by
  classical
  let S := Finset.univ.filter fun t => 0 ≤ effect (C t) i
  have hp : ∀ t ∈ S, Good true (effect (C t) i) := fun _ h => (Finset.mem_filter.mp h).2
  have hn : ∀ t ∈ Sᶜ, Good false (effect (C t) i) := fun t h =>
    le_of_not_ge (fun e => (Finset.mem_compl.mp h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
  obtain ⟨u,hu,hu',hl,he⟩ := many ht hv hc n _ hp
  obtain ⟨v,hv,hv',hl',he'⟩ := many ht hv hc n _ hn
  refine ⟨_,hu.1.append hv.1,?_,fun j => ?_,
    cushion hu' hv' (budget hb hs _) (budget hb hs _)⟩
  · rw [List.length_append,List.length_append,hl,hl',total,← Finset.sum_add_sum_compl S]
    omega
  · rw [effect_append,effect_append,he,he',volume,← Finset.sum_add_sum_compl S]
    omega

end VASS.Ordinary.Raw.Carrier

namespace VASS.Ordinary.Raw

open Carrier

theorem protected_tour : ProtectedTour := by
  intro d I _ G T p k i C hl hv ht hb hc hs
  obtain ⟨W,hW,hW',he⟩ := balance_drift hl hv ht hb i
  refine ⟨W ++ W,⟨hW.1.append hW.1,fun _ h => List.mem_append_left _ (hW.2 h)⟩,?_,?_,
    produce hW hv hW' hc hs i⟩
  · rw [List.length_append]
    exact (show W.length+W.length ≤ 2*half k by omega).trans (Nat.le_add_right ..)
  · intro hm
    rw [effect_append,he hm,add_zero]

end VASS.Ordinary.Raw
