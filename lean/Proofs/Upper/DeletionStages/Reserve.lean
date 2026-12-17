import Proofs.Upper.DeletionStages.Inventory

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}

variable [Fintype K] [Fintype I] [Fintype J] [Fintype O] [Fintype P]

theorem Rules.reserve (h : Rules S t A U b θ E M D R) (ht : 0 ≤ T)
    (he : Held S t b T E D m e) :
    -T ≤ E * (gain t m e + b * size e) ∧
      ∀ a, (t a).credit b (m a) (words e a) ≤ 2*T := by
  have hp := he.total
  rw [← sum_credit] at hp
  have hs := reserve_bound E T _ h.precision ht hp (fun a =>
    (he.safe a).floor (h.ready a) (he.count a).1 (he.count a).2 h.tests.1 ht)
  rwa [sum_credit] at hs

theorem Rules.convert (h : Rules S t A U b θ E M D R) (ht : 0 ≤ T)
    (he : Held S t b T E D m e) (ha : ¬ (e a).high (queries t a) (S.height (stage e))) :
    ∃ y, Held S t b T E D m y ∧ (∀ i, (words y i).Perm (words e i)) ∧
      peaks y ≤ peaks e ∧ activeCount y < activeCount e := by
  classical
  have hl := stage_lt ha
  obtain ⟨u,hp,hm,hu,hs⟩ := Holding.conversion (t a) b T S.input R _ _
    _ D M (m a) (e a) (h.ready a) (he.count a).1 (he.safe a) ha
    ((h.reserve ht he).2 a) (h.small a).1 (h.tests.2 _ hl)
  let y := Function.update e a u
  have hy : activeCount e = activeCount y + 1 := active_update hu
  have hj : stage y = stage e + 1 := by
    have := active_le e
    unfold stage
    omega
  have hi (i) : (words y i).Perm (words e i) := by
    by_cases hia : i = a
    · subst i;simpa [words,y] using hp
    · simp [words,y,hia]
  refine ⟨y,⟨he.count,?_,?_⟩,hi,?_,by omega⟩
  · intro i
    rw [hj]
    by_cases hia : i = a
    · subst i
      unfold y
      rw [Function.update_self]
      exact hs.mono (h.valid.advance _ hl)
    · unfold y
      rw [Function.update_of_ne hia]
      exact (he.safe i).mono (h.valid.monotone _ hl)
  · rw [same_gain _ _ hi,same_size hi]
    exact he.total
  · unfold peaks peakCharge
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    by_cases hia : i = a
    · subst i;simpa [y] using hm
    · simp [y,hia]

end VASS.Ordinary.Travel.Pricing.Shorten
