import Proofs.Upper.Minors.Minimal
import Proofs.Upper.Minors.Block

/-! A small generator hitting the requested coordinate, supported
on at most m+1 entries for m equations. No dependence on the total
number of columns is needed in this count. -/

namespace VASS.Linear

namespace Minor

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {δ n : ℕ}
    {x : I → ℕ} {i : I} {c : Fin n → I} {z : I → ℤ}

theorem Minimal.extract (h : Minimal A i x) (hc : ∀ k, 0 < x (c k))
    (hz : ∀ j, ∑ k, A j k * z k = 0) (he : ∀ j, (∀ k, c k ≠ j) → z j = 0)
    (hb : ∀ j, (z j).natAbs ≤ δ) (hp : ∃ k, 0 < z k) :
    ∃ u, Kernel A u ∧ 0 < u i ∧ (∀ j, x j = 0 → u j = 0) ∧ Bounded δ u ∧
      (support u).card ≤ n := by
  classical
  have hs (j) (hj : x j = 0) : z j = 0 :=
    he j fun k e => (hc k).ne' (e.symm ▸ hj)
  obtain ⟨hn,hi⟩ := h.orient hz hs hp
  let u := fun j => (z j).toNat
  refine ⟨u,fun j => ?_,by simp only [u];omega,fun j hj => by simp [u,hs j hj],
    fun j => ?_,?_⟩
  · simp only [read,u,Int.toNat_of_nonneg (hn _),hz]
  · have := hb j
    unfold u
    omega
  · have hr : support u ⊆ Finset.univ.image c := by
      intro j hj
      by_contra h₀
      have he' := he j (fun k e => h₀ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,e⟩))
      simp [u,he'] at hj
    exact (Finset.card_le_card hr).trans (Finset.card_image_le.trans (by simp))

theorem from_minimal (h : Minimal A i x) (hb : MinorBound A δ) :
    ∃ u, Kernel A u ∧ 0 < u i ∧ (∀ j, x j = 0 → u j = 0) ∧ Bounded δ u ∧
      ∃ n, (support u).card ≤ n+1 ∧ ∃ r : Fin n → J, Function.Injective r := by
  obtain ⟨n,r,c,z,hr,_,hc,hz,he,hb',hn⟩ := supported hb h.1 ⟨i,h.2.1⟩
  have he' : ∃ u, Kernel A u ∧ 0 < u i ∧ (∀ j, x j = 0 → u j = 0) ∧ Bounded δ u ∧
      (support u).card ≤ n+1 := by
    rcases lt_or_gt_of_ne hn with hp|hp
    · exact h.extract (z := fun k => -z k) hc
        (fun j => by simp only [mul_neg,Finset.sum_neg_distrib,hz,neg_zero])
        (fun j e => by simp [he j e]) (fun j => by simpa using hb' j)
        ⟨c 0,neg_pos.mpr hp⟩
    exact h.extract hc hz he hb' ⟨c 0,hp⟩
  obtain ⟨u,hu,hi,hs,hh,hl⟩ := he'
  exact ⟨u,hu,hi,hs,hh,n,hl,r,hr⟩

end Minor

theorem sparse_hit : SparseHit := by
  intro I J _ _ A δ x i h hx hi
  obtain ⟨v,hv,hv'⟩ := Minor.minimize hx hi
  obtain ⟨u,hu,hp,hs,hb,n,hl,r,hr⟩ := Minor.from_minimal hv h
  have he : n ≤ Fintype.card J := by simpa using Fintype.card_le_of_injective r hr
  exact ⟨u,hu,hp,fun j e => hs j (hv' j e),hb,hl.trans (Nat.succ_le_succ he)⟩

end VASS.Linear
