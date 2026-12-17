import Proofs.Upper.FreeTape.Join
import Proofs.Upper.Walk

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q k n b t L H M N X Y K : ℕ} {G E w u v c : List (Arc d)}
    {x y z : Config d} {π : Price d} {i j l : Fin d}
    {A B : Tape d} {f g : ℕ → ℕ} {a : Arc d}

theorem Valid.append (h : A.Valid G π i j p q L x y) (h' : B.Valid G π i j p q L y z) :
    (join A B).Valid G π i j p q L x z := by
  have at_right (k) (l) := old_right A B x.stock y.stock h.finish k l
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun l => (at_right B.length l).trans (h'.finish l),?_⟩
  · intro t ht
    by_cases ha : t < A.length
    · simpa only [join,glue,if_pos ha] using h.literals t ha
    · rw [length_join] at ht
      simpa only [join,glue,if_neg ha] using h'.literals (t-A.length) (by omega)
  · intro t ht
    by_cases ha : t < A.length
    · simpa only [join,glue,if_pos ha] using h.increment t ha
    · rw [length_join] at ht
      simpa only [join,glue,if_neg ha] using h'.increment (t-A.length) (by omega)
  · intro t ht
    by_cases ha : t < A.length
    · simpa only [join,glue,if_pos ha] using h.free t ha
    · rw [length_join] at ht
      simpa only [join,glue,if_neg ha] using h'.free (t-A.length) (by omega)
  · intro t ht
    by_cases ha : t < A.length
    · simpa only [join,glue,if_pos ha] using h.direction t ha
    · rw [length_join] at ht
      simpa only [join,glue,if_neg ha] using h'.direction (t-A.length) (by omega)
  · intro t ht
    by_cases ha : t < A.length
    · simpa only [join,glue,if_pos ha] using h.first t ha
    · rw [length_join] at ht
      simpa only [join,glue,if_neg ha] using h'.first (t-A.length) (by omega)
  · intro t ht
    by_cases ha : t < A.length
    · simpa only [join,glue,if_pos ha] using h.second t ha
    · rw [length_join] at ht
      simpa only [join,glue,if_neg ha] using h'.second (t-A.length) (by omega)
  · intro t ht l
    rcases le_total t A.length with he|he
    · rw [old_left _ _ _ he];exact h.legal t he l
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [at_right]
    rw [length_join] at ht
    exact h'.legal _ (by omega) _
  · intro X Z m hg hz
    let Y := fun l => ((join A B).read X m A.length l).toNat
    have hy (l) : (join A B).read X m A.length l = Y l := by
      have he := hg _ (show A.length ≤ (join A B).length from Nat.le_add_right ..) l
      rw [old_left _ _ _ le_rfl,h.finish] at he
      exact (Int.toNat_of_nonneg (by omega)).symm
    obtain ⟨u,hu⟩ := h.restore X Y m (by
      intro k hk l
      have he := hg k (hk.trans (Nat.le_add_right ..)) l
      rwa [old_left _ _ _ hk,read_left _ _ _ _ hk] at he)
      (by intro l;rw [← hy,read_left _ _ _ _ le_rfl])
    obtain ⟨v,hv⟩ := h'.restore Y Z (tail A m) (by
      intro k hk l
      have he := hg (A.length+k) (Nat.add_le_add_left hk _) l
      rwa [at_right,read_right _ _ _ _ _ hy] at he)
      (by intro l;rw [← read_right A B X Y m hy];exact hz l)
    exact ⟨_,hu.append hv⟩

end VASS.Ordinary.Raw.Reward.Layers.Tape
