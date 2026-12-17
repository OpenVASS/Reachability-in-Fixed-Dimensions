import Proofs.Upper.RetainStock.Account

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

/-- Carrying surplus on tested sites does not weaken protection. -/
theorem Protects.mono (h : Protects T K x q) (hk : 1 ≤ K)
    (he : ∀ i ∈ T, x i ≤ z i) : Protects T K z q := by
  intro u hu
  have ht : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hp := h u hu
  rw [mass_add] at hp ⊢
  nlinarith only [hp, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (mass_le he))]

theorem Regular.nil : Regular T K x ([] : List (Visit d P)) := by
  intro us D vs h
  simp at h

theorem Regular.cons (h : Regular T K (x+D.moves.sum) ds)
    (hp : Protects T K x D.moves) (hc : travel T D.moves ≤ K * mass T (x+D.moves.sum)) :
    Regular T K x (D::ds) := by
  intro us C vs he
  cases us with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    simpa using And.intro hp hc
  | cons E us =>
    obtain ⟨rfl,he'⟩ := List.cons.inj he
    simpa only [moves_cons,List.sum_append,add_assoc] using h _ _ _ he'

/-- WA §6.3, first pass. x is the nominal entrance and z includes all
surplus carried from earlier positions. -/
theorem first (h : Retention G A P T K) (hk : 1 ≤ K) (hv : Visits G A a b cs)
    (hp : Ledger.Paid T x (moves cs)) (he : ∀ i ∈ T, x i ≤ z i) :
    ∃ ds r, Visits G A a b ds ∧ Changes T cs ds r ∧ Ledger.Paid T z (moves ds) ∧ Regular T K z ds := by
  induction hv generalizing x z with
  | nil => exact ⟨[],[],.nil _,.nil,hp.mono he,.nil⟩
  | @cons C b cs hc _ ih =>
    rw [moves_cons] at hp
    obtain ⟨q,ho,hb,hr⟩ := h C hc x (x+C.moves.sum) hp.first
      (fun _ hi => hp.first.finish hi) (fun _ _ => le_rfl)
    have hn (i) (hi : i ∈ T) : (C.moves.sum-q.sum) i ≤ 0 :=
      sub_nonpos.mpr (le_of_add_le_add_left (hr.exit i hi))
    have hm (i) (hi : i ∈ T) : (x+C.moves.sum) i ≤ (z+q.sum) i :=
      (hr.exit i hi).trans (add_le_add (he i hi) le_rfl)
    obtain ⟨ds,r,hd,ha,ht,hg⟩ := ih hp.last hm
    refine ⟨replace C q::ds,_,.cons (valid_replace hc ho) hd,ha.cons hb hn,
      (hr.paid.mono he).append ht,?_⟩
    exact Regular.cons hg (hr.protect.mono hk he)
      (hr.cost.trans (mul_le_mul_of_nonneg_left (mass_le hm) (Nat.cast_nonneg _)))

end Retain
end VASS.Ordinary.Raw.Terminal
