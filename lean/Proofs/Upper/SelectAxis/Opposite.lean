import Statements.Opposite
import Proofs.Upper.SelectAxis.Theorem

/-! A positive slope difference is forbidden in either orientation.
A zero slope is impossible for a mixed guard. -/

namespace VASS.Ordinary.Raw

open Linear.Ordered
variable {d L M N B D E R F T : ℕ} {J : Journey d}
    {G w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Axis d} {C : Chart d} {a b s t : ℤ}

namespace Selection

theorem different (hu : Unrelated J F) (hij : i ≠ j) (hi : Unfunded J F i)
    (hj : Unfunded J F j) (hp : π.Proper J.graph) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : ∀ c, SimpleCycle J.graph c →
      (m : ℤ)*effect c i - (n : ℤ)*effect c j = t*cost π.row c) : False := by
  rcases le_total 0 t with h|h
  · apply hu i j hij hi hj
    refine ⟨m,n,hm,hn,?_⟩
    intro c hc
    exact sub_nonneg.mp ((he _ hc).symm ▸ mul_nonneg h (hp.cycles _ hc))
  · apply hu j i hij.symm hj hi
    refine ⟨n,m,hn,hm,?_⟩
    intro c hc
    exact sub_nonpos.mp ((he _ hc).symm ▸ mul_nonpos_of_nonpos_of_nonneg h (hp.cycles _ hc))

theorem not_zero (hs : BothSigns G j) (hp : π.Proper G) (ha : 0 < a)
    (he : ∀ c, SimpleCycle G c → a*effect c j = t*cost π.row c) : False := by
  rcases le_total 0 t with h|h
  · obtain ⟨c,hc,hc'⟩ := hs.2
    exact (mul_neg_of_pos_of_neg ha hc').not_ge
      ((he _ hc).symm ▸ mul_nonneg h (hp.cycles _ hc))
  · obtain ⟨c,hc,hc'⟩ := hs.1
    exact (mul_pos ha hc').not_ge
      ((he _ hc).symm ▸ mul_nonpos_of_nonpos_of_nonneg h (hp.cycles _ hc))

theorem opposite (hu : Unrelated J F) (hij : i ≠ j) (hi : Unfunded J F i)
    (hj : Unfunded J F j) (hp : π.Proper J.graph) (h : A.Valid J.graph π i B)
    (hj' : ¬A.Support J.graph π i j) : Opposite J.graph π i j B := by
  have he {w} (hw : SimpleCycle J.graph w) := Axis.no_support hj' hw
  rcases lt_trichotomy (A.stride j) 0 with ht|ht|ht
  · refine ⟨(-A.stride j).toNat,A.scale,A.fee j,by omega,h.pos,?_,h.size,h.fee j,?_⟩
    · have := h.stride j
      omega
    · intro c hc
      rw [Int.toNat_of_nonneg (by omega),neg_mul,he hc]
      ring
  · refine False.elim (not_zero (t := A.fee j) hj.1 hp
      (by exact_mod_cast h.pos : (0 : ℤ) < A.scale) ?_)
    intro c hc
    rw [he hc,ht,zero_mul,zero_add]
  · refine False.elim (different (t := A.fee j) (n := (A.stride j).toNat)
      hu hij.symm hj hi hp h.pos (by omega) ?_)
    intro c hc
    rw [Int.toNat_of_nonneg ht.le,he hc]
    ring

end Selection
end VASS.Ordinary.Raw
