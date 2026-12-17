import Proofs.Upper.RangeStock.Max

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {M : Stock d} {f : ℝ → ℕ} {g : Stock d → ℝ}

namespace Mark

def Stable (T : Finset (Fin d)) (f : ℝ → ℕ) (n : ℕ) (x : Stock d) (cs : List (Visit d P)) :=
  ∀ us, us <+: cs → f (mass T (x+(moves us).sum)) ≤ n

theorem Stable.cons (hc : f (mass T x) ≤ n) (h : Stable T f n (x+C.moves.sum) cs) :
    Stable T f n x (C::cs) := by
  intro us hu
  rcases List.prefix_cons_iff.mp hu with rfl|⟨vs,rfl,hv⟩
  · simpa using hc
  simpa only [moves_cons,List.sum_append,add_assoc] using h vs hv

theorem section_end (cs : List (Visit d P)) (hc : f (mass T x) ≤ n) :
    Stable T f n x cs ∨
    ∃ us C ds, cs = us ++ C::ds ∧ Stable T f n x us ∧
      n < f (mass T (x+(moves us).sum+C.moves.sum)) := by
  induction cs generalizing x with
  | nil =>
    left
    intro us hu
    obtain rfl := List.eq_nil_of_prefix_nil hu
    simpa using hc
  | cons D cs ih =>
    by_cases he : f (mass T (x+D.moves.sum)) ≤ n
    · rcases ih he with h|⟨us,C,ds,rfl,h,h'⟩
      · exact .inl (h.cons hc)
      refine .inr ⟨D::us,C,ds,rfl,h.cons hc,?_⟩
      simpa only [moves_cons,List.sum_append,add_assoc] using h'
    refine .inr ⟨[],D,cs,rfl,?_,?_⟩
    · intro us hu
      obtain rfl := List.eq_nil_of_prefix_nil hu
      simpa using hc
    simpa using lt_of_not_ge he

theorem classify (hl : 1 ≤ L) (hp : Ledger.Paid T x (moves cs))
    (hm : Maximum M x (cs++ds))
    (hs : Stable T (score T M L) (score T M L (mass T x)) x cs) :
    Range T L x cs ds := by
  obtain ⟨us,hu,hb⟩ := boundary (mass T) x cs
  let β := mass T (x+(moves us).sum)
  have h : MassCap T x cs β := hb
  refine ⟨β,h,?_⟩
  rcases le_or_gt β (L * mass T x) with he|he
  · exact .inl he
  refine .inr ⟨low T M (mass T x),le ..,?_,?_⟩
  · intro vs hv i hi
    exact ((hm i).1 _ (List.prefix_append_of_prefix hv)).trans (Finset.mem_filter.mp hi).2
  intro i hi
  have hg := gap h.entry (hs us hu) he hi
  have hn : 0 ≤ β := (mass_nonneg (fun _ hj => hp.start hj)).trans h.entry
  have hb' : β ≤ L*β := le_mul_of_one_le_left hn (by exact_mod_cast hl)
  obtain ⟨vs,hv,he'⟩ := (hm i).2
  rw [← he'] at hg
  rcases List.prefix_or_prefix_of_prefix hv (List.prefix_append cs ds) with hv'|⟨ws,rfl⟩
  · exact (not_lt.mpr ((h.bound hp vs hv' i (Finset.mem_sdiff.mp hi).1).trans hb') hg).elim
  exact ⟨ws,(List.prefix_append_right_inj cs).mp hv,by
    simpa only [moves_append,List.sum_append,add_assoc] using hg⟩

end Mark
end Retain
end VASS.Ordinary.Raw.Terminal
