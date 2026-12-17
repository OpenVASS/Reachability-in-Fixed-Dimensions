import Proofs.Upper.RetainStock.First

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

theorem Regular.left (h : Regular T K x (cs++ds)) : Regular T K x cs := by
  intro us C vs hc
  exact h us C (vs++ds) (by rw [hc,List.append_assoc,List.cons_append])

theorem Regular.right (h : Regular T K x (cs++ds)) :
    Regular T K (x+(moves cs).sum) ds := by
  intro us C vs hc
  have hh := h (cs++us) C vs (by rw [hc,List.append_assoc])
  simpa only [moves_append,List.sum_append,add_assoc] using hh

theorem Regular.cuts (h : Regular T K x ds) (hk : 1 ≤ K) (hp : Ledger.Paid T x (moves ds))
    (hu : u <+: moves ds) : mass T x ≤ (K : ℝ)^ds.length * mass T (x+u.sum) := by
  induction ds generalizing u x with
  | nil =>
    obtain rfl := List.eq_nil_of_prefix_nil hu
    simp
  | cons C ds ih =>
    have hc : Protects T K x C.moves := by simpa using (h [] C ds rfl).1
    rw [moves_cons] at hp hu
    rw [List.length_cons,pow_succ']
    rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append C.moves (moves ds)) with hv|⟨p,rfl⟩
    · apply (hc _ hv).trans
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg fun _ hi => hp _ hu _ hi)
      exact le_mul_of_one_le_right (Nat.cast_nonneg K)
        (one_le_pow₀ (by exact_mod_cast hk))
    have hr : Regular T K (x+C.moves.sum) ds := by
      have hh : Regular T K x ([C]++ds) := h
      simpa using hh.right
    have hv := ih hr hp.last ((List.prefix_append_right_inj _).mp hu)
    rw [List.sum_append,← add_assoc,mul_assoc]
    exact (hc _ (List.prefix_refl _)).trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg K))

theorem regular_bounds : RegularBounds := by
  intro d P T K x us ds vs hk h hp y
  rw [moves_append,moves_append] at hp
  have hh := h.left.right
  exact ⟨fun _ hu => hh.cuts hk hp.first.last hu,hh.cuts hk hp.first.last (List.prefix_refl _)⟩

end Retain
end VASS.Ordinary.Raw.Terminal
