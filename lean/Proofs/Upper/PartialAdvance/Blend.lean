import Proofs.Upper.PartialAdvance.Discover

/-! An exact decomposition into small plans preserves the loan. Its
entrance is linear in the original stock on the omitted tests. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Credit

theorem combine (h : Advance f C T b x cs ds p₁ r₁ t₁)
    (g : Advance f C T c y cs ds p₂ r₂ t₂)
    (hp : Together p₁ p₂ p) (hc : expense p = expense p₁ + expense p₂) :
    ∃ r t, Advance f C T (b+c) (x+y) cs ds p r t ∧ Together r₁ r₂ r := by
  obtain ⟨r,hr,he⟩ := h.early.add g.early
  obtain ⟨t,ht,hl⟩ := h.late.add g.late
  refine ⟨r,t,⟨he,hl,?_,?_,?_,?_⟩,hr⟩
  · exact hr.paid h.supply g.supply
  · rw [hr.total,add_add_add_comm]
    exact ht.paid h.tail g.tail
  · rw [List.sum_append,hr.total,ht.total,add_add_add_comm,hp.total,← h.preserve.1,
      ← g.preserve.1,List.sum_append,List.sum_append]
  · rw [expense_append,hc]
    have h₁ := h.preserve.2
    have h₂ := g.preserve.2
    rw [expense_append] at h₁ h₂
    apply le_trans _ (show expense r₁ + expense t₁ + (expense r₂ + expense t₂) ≤
      expense p₁ + expense p₂ from fun i => add_le_add (h₁ i) (h₂ i))
    rw [add_add_add_comm (expense r₁)]
    exact fun i => add_le_add (hr.cost i) (ht.cost i)

theorem lending_add (T R : Finset (Fin d)) (x y : Stock d) :
    lending T R (x+y) = lending T R x + lending T R y := by
  funext i
  by_cases h : i ∈ T \ R <;> simp [lending,h]

theorem lending_scale (T R : Finset (Fin d)) (x : Stock d) (α : ℝ) :
    lending T R (α • x) = α • lending T R x := by
  funext i
  by_cases h : i ∈ T \ R <;> simp [lending,h]

theorem blend (h : Blend f C T B cs x p) (he : gainBound T.card B ≤ E)
    (hu : Greedy.Uses f S cs) (hd : Greedy.Complete f S T.card ds) (hr : R ⊆ T) :
    ∃ r t, Advance f C T ((E : ℝ) • lending T R x) x cs ds p r t ∧ CoversCuts R E x p r := by
  induction h with
  | small ha hp => exact small hp he ha hu hd hr
  | scale ha _ ih =>
    obtain ⟨r,t,h',hc⟩ := ih
    rw [lending_scale,smul_comm (E : ℝ)]
    exact ⟨_,_,h'.scale ha,hc.scale ha⟩
  | add _ _ hp hc ih ig =>
    obtain ⟨r₁,t₁,h₁,hc₁⟩ := ih
    obtain ⟨r₂,t₂,h₂,hc₂⟩ := ig
    obtain ⟨r,t,ht,hg⟩ := combine h₁ h₂ hp hc
    rw [lending_add,smul_add]
    exact ⟨_,_,ht,hc₁.combine hc₂ hp hg⟩

theorem move (he : gainBound T.card (rayCost d cs.length M) ≤ E)
    (hm : SmallColumns C M) (hs : Greedy.Uses f S cs) (hd : Greedy.Complete f S T.card ds)
    (ha : Assigned f C cs p) (hp : Paid T x p) (hr : R ⊆ T) :
    ∃ r t, Advance f C T ((E : ℝ) • lending T R x) x cs ds p r t ∧ CoversCuts R E x p r := by
  let y : Stock d := fun i => max (x i) 0
  have hy : Paid T y p := hp.mono (fun i _ => le_max_left ..)
  have hf (i) (hi : i ∈ T) : y i = x i := max_eq_left (hp.start hi)
  have hb : lending T R y = lending T R x := by
    funext i
    by_cases hi : i ∈ T \ R
    · simp [lending,hi,hf _ (Finset.mem_sdiff.mp hi).1]
    simp [lending,hi]
  have hl := advance_rays _ _ _ _ _ y _ hm ha (fun _ => le_max_right ..) hy
  obtain ⟨r,t,h,hg⟩ := blend hl he hs hd hr
  rw [hb] at h
  refine ⟨r,t,{h with tail := h.tail.mono ?_},?_⟩
  · intro i hi
    simp only [Pi.add_apply,hf _ hi,le_refl]
  · have hm' : mass R y = mass R x := Finset.sum_congr rfl (fun i hi => hf i (hr hi))
    intro u hu i hi
    simpa only [hm',hf _ (hr hi)] using hg _ hu i hi

end Credit
end VASS.Linear.Ledger
