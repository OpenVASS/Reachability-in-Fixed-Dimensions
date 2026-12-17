import Proofs.Upper.AdvanceSupport.Scale

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

def Touches (R : Finset (Fin d)) (p : List (Stock d)) :=
  ∃ u, u <+: p ∧ ∃ i ∈ R, 0 < u.sum i

theorem Touches.first (h : Touches R p) :
    ∃ u v q, p = (u++[v])++q ∧ ¬Touches R u ∧ ∃ i ∈ R, 0 < (u++[v]).sum i := by
  induction p using List.reverseRecOn with
  | nil =>
    obtain ⟨u,hu,i,_,hi⟩ := h
    obtain rfl := List.eq_nil_of_prefix_nil hu
    simp at hi
  | append_singleton p v ih =>
    by_cases hp : Touches R p
    · obtain ⟨u,w,q,rfl,hq,hi⟩ := ih hp
      exact ⟨u,w,q++[v],List.append_assoc ..,hq,hi⟩
    obtain ⟨t,ht,i,hi,he⟩ := h
    rcases List.prefix_or_prefix_of_prefix ht (List.prefix_append p [v]) with h'|⟨w,rfl⟩
    · exact (hp ⟨t,h',i,hi,he⟩).elim
    have hw := (List.prefix_append_right_inj p).mp ht
    rcases List.prefix_cons_iff.mp hw with rfl|⟨s,rfl,hs⟩
    · exact (hp ⟨_,by simp,i,hi,he⟩).elim
    obtain rfl := List.eq_nil_of_prefix_nil hs
    exact ⟨p,v,[],(List.append_nil _).symm,hp,i,hi,he⟩

theorem quiet (h : Paid R 0 p) (hn : ¬Touches R p) (hi : i ∈ R) :
    p.sum i = 0 ∧ expense p i = 0 := by
  have zero (u) (hu : u <+: p) : u.sum i = 0 := by
    refine le_antisymm (le_of_not_gt fun e => hn ⟨u,hu,i,hi,e⟩) ?_
    simpa using h u hu i hi
  refine ⟨zero _ (List.prefix_refl _),?_⟩
  clear h hn
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p v ih =>
    have hp := zero p (List.prefix_append ..)
    have hv := zero _ (List.prefix_refl _)
    rw [List.sum_append,List.sum_singleton,Pi.add_apply,hp,zero_add] at hv
    rw [expense_append,Pi.add_apply,ih (fun _ hu => zero _ (List.prefix_append_of_prefix hu))]
    simp [expense,variation,hv]

theorem first_free (h : Paid T 0 ((u++[v])++q)) (hn : ¬Touches R u)
    (hr : R ⊆ T) (hb : ∀ i ∈ T, 0 ≤ b i) (hk : ∀ i ∈ T \ R, B ≤ b i)
    (he : ∀ i ∈ T, expense ((u++[v])++q) i ≤ B) :
    FreeOrder T b (u++[v]) := by
  intro i hi
  by_cases hin : i ∈ R
  · have hu := h.first.first.sub hr
    obtain ⟨h₁,h₂⟩ := quiet hu hn hin
    have hv := h.first.finish hi
    simp only [zero_add,List.sum_append,List.sum_singleton,Pi.add_apply,Pi.zero_apply,h₁] at hv
    simp only [expense_append,expense_cons,expense_nil,List.sum_append,List.sum_singleton,
      Pi.add_apply,h₁,h₂,variation,zero_add,add_zero,abs_of_nonneg hv,
      sub_self]
    exact mul_nonneg (by norm_num) (hb i hi)
  have h' := (he i hi).trans (hk i (Finset.mem_sdiff.mpr ⟨hi,hin⟩))
  rw [expense_append,Pi.add_apply] at h'
  linarith only [h',show 0 ≤ expense q i from expense_nonneg q i,(abs_le.mp (abs_sum (u++[v]) i)).1]

end VASS.Linear.Ledger
