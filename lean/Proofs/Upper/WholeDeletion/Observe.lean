import Proofs.Upper.WholeDeletion.Rows

namespace VASS.Ordinary.Travel.Pricing.Shorten.Packing

variable {d k l L B C H M : ℕ} {I J K : Type} [DecidableEq K]
  {Q : K → Query d J} {A : K → I → Arc d → ℤ}
  {e y : K → Holding d} {w : List (Arc d)}

variable {u v : List (Var d K J)} {s : K × J} {a c : K}
  {n f p : Inventory d K (Var d K J)}
variable [Fintype K] [DecidableEq J]

theorem extra_sum (u : List (Var d K J)) (Q : K → Query d J)
    (A : K → I → Arc d → ℤ) (i : I ⊕ K × J) :
    (u.map (column Q A i)).sum =
      (∑ a, reading (extended Q A a i) (groups a u).flatten) - adjustment u i := by
  induction u with
  | nil => cases i <;> simp [adjustment]
  | cons x u ih =>
    rw [List.map_cons,List.sum_cons,ih]
    rcases x with ⟨c,w⟩|s
    · have e (a) : reading (extended Q A a i) (groups a (.inl (c,w)::u)).flatten =
          (if c = a then reading (extended Q A c i) w else 0) +
            reading (extended Q A a i) (groups a u).flatten := by
        by_cases he : c = a
        · subst a; simp
        · simp [he]
      simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
        adjustment_left,column]
      abel
    · simp only [adjustment_right,groups_right,column]
      abel

theorem obs_eq (n : Inventory d K (Var d K J)) (Q : K → Query d J)
    (A : K → I → Arc d → ℤ) (i : I ⊕ K × J) :
    n.obs (slot Q A) (column Q A) i =
      observe (extended Q A) (unpack n) i - adjustment n.extra i := by
  rw [Inventory.obs,extra_sum,observe]
  simp only [slot,unpack,reading_append,Finset.sum_add_distrib]
  abel

theorem obs_common (n : Inventory d K (Var d K J)) (Q : K → Query d J)
    (A : K → I → Arc d → ℤ) (i : I) :
    n.obs (slot Q A) (column Q A) (.inl i) = observe A (unpack n) i := by
  rw [obs_eq,adjustment,sub_zero]; rfl

theorem obs_test (n : Inventory d K (Var d K J)) (Q : K → Query d J)
    (A : K → I → Arc d → ℤ) (a : K) (j : J) :
    n.obs (slot Q A) (column Q A) (.inr (a,j)) =
      reading ((Q a).test j) (unpack n a) - slack (a,j) n.extra := by
  rw [obs_eq,observe,Finset.sum_eq_single a]
  · simp [extended,adjustment]
  · intro c _ h
    simp [extended,Ne.symm h]
  · simp

theorem tests_eq (hz : n.obs (slot Q A) (column Q A) = 0) (a : K) (j : J) :
    reading ((Q a).test j) (unpack n a) = slack (a,j) n.extra := by
  have h := congrFun hz (.inr (a,j))
  rw [obs_test,Pi.zero_apply] at h
  exact sub_eq_zero.mp h

theorem positive (h : small f.extra B) (hn : 1 ≤ f.amount)
    (hz : f.obs (slot Q A) (column Q A) = 0) : 1 ≤ lengthSum (unpack f) := by
  apply length_positive h hn
  rintro he ⟨a,j⟩
  have ht := tests_eq hz a j
  obtain ⟨hw,hg⟩ := empty_unpack he a
  simpa [unpack,hw,hg] using ht.symm

end VASS.Ordinary.Travel.Pricing.Shorten.Packing
