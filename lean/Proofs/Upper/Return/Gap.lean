import Proofs.Upper.Return.Short
import Proofs.Upper.Accounting.Gap

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}

theorem ladder_mono (d L V M : ℕ) : Monotone (ladder d L V M) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [ladder];omega

theorem stored_mono {T K : ℕ} (h : T ≤ K) : storedSize d L T ≤ storedSize d L K := by
  unfold storedSize Store.width
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem gap (h : Legal S x w) (R : ℕ → ℕ) (hr : Monotone R) :
    ∃ k ≤ d, ∃ U ⊆ S, Below (S \ U) x w (R k) ∧
      ∀ i ∈ U, Reaches x w i (R (k+1)) := by
  classical
  let mark (u : List (Arc d)) (i : Fin d) := (x i + effect u i).toNat
  obtain ⟨k,hk,hgap⟩ := Scan.gap hr (w.inits.map mark) 0 1
  simp only [Fintype.card_fin,Nat.mul_one,Nat.zero_add] at hk hgap
  let U := S.filter fun i => Reaches x w i (R (k+1))
  refine ⟨k,hk,U,Finset.filter_subset ..,?_,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  intro u v he i hi
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hi
  rcases hgap i with hb | ⟨y,hy,ht⟩
  · have hm : mark u ∈ w.inits.map mark :=
      List.mem_map_of_mem ((List.mem_inits u w).mpr ⟨v,he.symm⟩)
    have he := hb _ hm
    unfold mark at he;omega
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    obtain ⟨b,hb⟩ := (List.mem_inits _ _).mp ha
    have hp := h a b hb.symm i hs
    exact False.elim (hn (Finset.mem_filter.mpr ⟨hs,a,b,hb.symm,by unfold mark at ht;omega⟩))

theorem ladder_gap (h : Legal S x w) (L V M : ℕ) :
    ∃ T ≤ ladder d L V M d, ∃ U ⊆ S, Below (S \ U) x w T ∧
      ∀ i ∈ U, Reaches x w i (shortSize d (storedSize d L T) V (M+1)) := by
  obtain ⟨k,hk,U,hs,hb,he⟩ := gap h _ (ladder_mono d L V M)
  refine ⟨_,ladder_mono d L V M hk,U,hs,hb,?_⟩
  intro i hi
  obtain ⟨u,v,hu,hv⟩ := he i hi
  rw [ladder] at hv
  exact ⟨u,v,hu,by omega⟩

end VASS.Ordinary.Travel
