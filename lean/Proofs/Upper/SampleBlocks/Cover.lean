import Proofs.Upper.SampleBlocks.Join

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

structure Covers (T : Finset (Fin d)) (x : Stock d) (p u : List (Stock d))
    (a : ℕ → ℝ) (M F : ℝ) : Prop where
  length : u.length = p.length
  read : ∀ t (ht : t < u.length) (ht' : t < p.length), u[t] = a t • p[t]
  stop : a p.length = 0
  bounds : ∀ t < p.length,
    (0 ≤ a t ∧ a t ≤ 1) ∧ a t * levelAt T x p t ≤ M ∧ a t * levelAt T x p (t+1) ≤ M
  cost : chargeAt T x p a ≤ F

namespace Covers

theorem start (h : Covers T x p u a M F) : 0 ≤ a 0 := by
  rcases p.length.eq_zero_or_pos with he|he
  · rw [← he,h.stop]
  · exact (h.bounds _ he).1.1

theorem sample (h : Covers T x p u a M F) (hp : Ledger.Paid T x p) (hm : 0 ≤ M) :
    Sample T x p a M F := by
  have h₁ : 0 ≤ a 0 * mass T x :=
    mul_nonneg h.start (mass_nonneg fun _ hi => hp.start hi)
  have h₂ : 0 ≤ toll T x p a :=
    Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (level_nn (Finset.Subset.refl T) hp _)
  have h₃ : toll T x p a ≤ F := (le_add_of_nonneg_left h₁).trans h.cost
  exact ⟨hm,h₂.trans h₃,fun t ht => (h.bounds t ht).1,fun t ht => (h.bounds t ht).2.1,
    fun t ht => (h.bounds t ht).2.2,h₃⟩

theorem ofFn (h : Covers T x (List.ofFn f) u a M F) : u = discount f a := by
  unfold discount
  refine List.ext_getElem (by rw [h.length,List.length_ofFn,List.length_ofFn]) ?_
  intro t ht _
  rw [h.read t ht (by rwa [← h.length]),List.getElem_ofFn,List.getElem_ofFn]

theorem append (h : Covers T x p u a M F) (g : Covers T (x+p.sum) q v b M J)
    (hp : Ledger.Paid T x p) :
    Covers T x (p++q) (u++v) (joinAt p.length a b) M (F+J) := by
  refine ⟨by simp [h.length,g.length],?_,?_,?_,(charge_join hp h.stop g.start q).trans
    (add_le_add h.cost g.cost)⟩
  · intro t hu ht
    rcases lt_or_ge t p.length with hl|hr
    · rw [List.getElem_append_left (by rwa [h.length] : t < u.length),
        List.getElem_append_left hl,join_left _ _ hl,h.read _ _ hl]
    · rw [List.getElem_append_right (by rwa [h.length] : u.length ≤ t),
        List.getElem_append_right hr,joinAt,if_neg (not_lt.mpr hr)]
      simp only [h.length]
      exact g.read _ _ _
  · rw [List.length_append,join_right,g.stop]
  · intro t ht
    rw [List.length_append] at ht
    rcases lt_or_ge t p.length with hl|hr
    · rw [join_left _ _ hl,level_left _ _ _ hl.le,level_left _ _ _ hl]
      exact h.bounds t hl
    · obtain ⟨k,rfl⟩ := Nat.le.dest hr
      rw [join_right,level_right,add_assoc,level_right]
      exact g.bounds k (by omega)

end Covers

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
