import Proofs.Upper.FreeSelection.Choice

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : ℕ} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}
variable {R μ : ℕ → ℕ} {Ω Ω' : Finset (Letter d L)}

open Greedy

namespace Free

theorem success (hc : VisitTest G A L μ) (h : Visits G A a b (us++C::vs))
    (hu : Uses Visit.letter Ω (us++C::vs)) (hf : Full Visit.letter Ω (C::vs))
    (ht : AllRaised G A T C.last) (B : ℕ) : Choice G A (μ B) T a b (us++C::vs) := by
  obtain ⟨c,h₁,h₂⟩ := h.divide
  obtain ⟨rfl,hv,hw⟩ := h₂.bounds
  obtain ⟨hg,ha⟩ := h.coarsens
  have h' : Ledger.Assigned Visit.letter Letter.generates (us++C::vs)
      ((us++C::vs).map fun D => D.moves.sum) := ha
  obtain ⟨m,hm,he⟩ := h'.relocate hu hf
  obtain ⟨t,hy,hy'⟩ := visit_pools G A T b C vs h₂ ht m hm
  intro j hj _
  refine ⟨t,(hy.sub (hj.trans h₁.le) le_rfl).relax (hc.cap B) le_rfl,?_,?_⟩
  · have hl : (C::vs).length = m.length := List.Forall₂.length_eq hm
    rw [← List.length_map (f := Site.move),hy',← hl,List.length_append]
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (hc.positive _))
  · rw [hy']
    exact hg.preserves.trans he

theorem continue_after (hc : VisitTest G A L μ) (h : Visits G A a b (us++C::vs))
    (hf : ¬ AllRaised G A B C.last) (hB : B ≤ X)
    (ht : Choice G A (μ X) T (C.last+1) b vs) :
    Choice G A (μ X) T a b (us++C::vs) := by
  obtain ⟨c,h₁,h₂⟩ := h.divide
  obtain ⟨rfl,hv,hw⟩ := h₂.bounds
  have hu := h₁.append (Visits.cons hv (.nil _))
  have hn : us++[C] ≠ [] := by simp
  have h' := failed hc hu hv.end_le hn hf hB T
  simpa only [List.append_assoc,List.singleton_append] using
    h'.append ht (hu.nonnil hn) hw.le

end Free
end VASS.Ordinary.Raw.Terminal
