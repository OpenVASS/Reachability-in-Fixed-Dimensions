import Statements.Carrier
import Proofs.Upper.Axes.Insert

namespace VASS.Ordinary.Raw.Carrier

open Rounding
variable {d k p q M N B a b L : ℕ} {G T W w u v c : List (Arc d)}
    {i j : Fin d} {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {f : Bool}

def half (k : ℕ) := k + 2*(k*k*k)

theorem balance_drift (hl : G.length ≤ k) (hv : BoundUpdates G k) (ht : Tour G p T)
    (hb : T.length ≤ k) (i : Fin d) :
    ∃ w, Tour G p w ∧ w.length ≤ half k ∧ (BothSigns G i → effect w i = 0) := by
  have h₁ : T.length ≤ half k := hb.trans (Nat.le_add_right ..)
  by_cases hm : BothSigns G i
  · by_cases he : effect T i = 0
    · exact ⟨T,ht,h₁,fun _ => he⟩
    have h₂ : ∃ c, SimpleCycle G c ∧
        (0 < effect c i ∧ effect T i < 0 ∨ effect c i < 0 ∧ 0 < effect T i) := by
      rcases lt_or_gt_of_ne he with h|h
      · obtain ⟨c,hc,hc'⟩ := hm.1
        exact ⟨_,hc,.inl ⟨hc',h⟩⟩
      · obtain ⟨c,hc,hc'⟩ := hm.2
        exact ⟨_,hc,.inr ⟨hc',h⟩⟩
    obtain ⟨c,hc,hg⟩ := h₂
    have hc' := hc.length_le.trans hl
    have hc'' : c ⊆ G := by obtain ⟨_,h⟩ := hc.1;exact h.subset
    have hd := (effect_bound hc'' i k (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ hc')
    have hh := (effect_bound ht.1.subset i k (fun _ h => hv _ h _)).trans
      (Nat.mul_le_mul_right _ hb)
    obtain ⟨u,hu,hu',hu''⟩ := ht.amplify [c]
      (fun _ e => List.mem_singleton.mp e ▸ hc) (effect T i).natAbs
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hu' hu''
    let r := (effect c i).natAbs - 1
    refine ⟨copies T r ++ u,⟨(ht.1.copies _).append hu.1,fun _ h =>
      List.mem_append_right _ (hu.2 h)⟩,?_,fun _ => ?_⟩
    · rw [List.length_append,copies_length,hu',half]
      have := Nat.mul_le_mul ((Nat.sub_le (effect c i).natAbs 1).trans hd) hb
      have := Nat.mul_le_mul hh hc'
      unfold r
      omega
    · rw [effect_append,effect_copies,hu'',← add_assoc,
        show (r : ℤ)*effect T i + effect T i = ((r : ℤ)+1)*effect T i by ring]
      unfold r
      rcases hg with ⟨hp,hn⟩|⟨hn,hp⟩
      · rw [show (((effect c i).natAbs - 1 : ℕ) : ℤ) + 1 = effect c i by omega,
          show ((effect T i).natAbs : ℤ) = -effect T i by omega];ring
      · rw [show (((effect c i).natAbs - 1 : ℕ) : ℤ) + 1 = -effect c i by omega,
          show ((effect T i).natAbs : ℤ) = effect T i by omega];ring
  · exact ⟨T,ht,h₁,fun h => False.elim (hm h)⟩

end VASS.Ordinary.Raw.Carrier
