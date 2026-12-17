import Statements.PartialAdvance
import Proofs.Upper.AdvanceStock.Theorem

/-! A first nonzero occurrence on a retained zero coordinate has
no earlier debits there. Every other coordinate is already funded. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Credit

theorem move_prefix (hs : Greedy.Uses f S cs) (hf : Greedy.Full f S ds)
    (ha : Assigned f C cs (u++q)) (hp : Paid T x (u++q)) (hb : FreeOrder T b u) :
    ∃ r t, Advance f C T b x cs ds (u++q) r t ∧ r.sum = u.sum := by
  obtain ⟨us,vs,rfl,h₁,h₂⟩ := ha.cut
  obtain ⟨r,hr,he⟩ := h₁.relocate (hs.subset (List.subset_append_left ..)) hf
  let w := us.map (fun _ => (0 : Stock d))
  have hw : Assigned f C us w := Assigned.zero ..
  refine ⟨r,w++q,⟨hr,hw.append h₂,(hb.replace he).paid,?_,?_,?_⟩,he.1⟩
  · rw [he.1]
    apply (Paid.zeros us (fun _ hi => hp.first.finish hi)).append
    simpa using hp.last
  · simp [w,he.1]
  · simp only [w,expense_append,expense_zero,zero_add]
    exact fun i => add_le_add (he.2 i) le_rfl

theorem first_piece (hp : Paid T x ((u++[v])++q)) (hn : ¬Touches R u)
    (hr : R ⊆ T) (hx : ∀ i ∈ R, x i = 0)
    (hb : ∀ i ∈ T, 0 ≤ b i) (hk : ∀ i ∈ T \ R, (B : ℝ)+1 ≤ b i)
    (he : ∀ i ∈ T, expense ((u++[v])++q) i ≤ B) :
    FreeOrder T b (u++[v]) := by
  intro i hi
  by_cases hin : i ∈ R
  · have hh : Paid R 0 ((u++[v])++q) := (hp.sub hr).mono fun j hj => (hx j hj).le
    exact first_free (B := B) hh hn (Finset.Subset.refl _) (fun j hj => hb _ (hr hj))
      (by simp) (fun j hj => he _ (hr hj)) i hin
  have h' := (he i hi).trans ((le_add_of_nonneg_right zero_le_one).trans
    (hk i (Finset.mem_sdiff.mpr ⟨hi,hin⟩)))
  rw [expense_append,Pi.add_apply] at h'
  linarith only [h',show 0 ≤ expense q i from expense_nonneg q i,
    (abs_le.mp (abs_sum (u++[v]) i)).1]

theorem phase (hs : Greedy.Uses f S cs) (hf : Greedy.Full f S ds)
    (ha : Assigned f C cs p) (hp : Paid T x p) (hz : Separated R p)
    (he : ∀ i ∈ T, expense p i ≤ B) (hr : R ⊆ T) (hx : ∀ i ∈ R, x i = 0)
    (hb : ∀ i ∈ T, 0 ≤ b i) (hk : ∀ i ∈ T \ R, (B : ℝ)+1 ≤ b i)
    (hn : Touches R p) :
    ∃ i ∈ R, ∃ r t, Advance f C T b x cs ds p r t ∧ 1 ≤ r.sum i := by
  obtain ⟨u,v,q,rfl,hu,i,hi,hh⟩ := hn.first
  obtain ⟨r,t,h,hr'⟩ := move_prefix hs hf ha hp (first_piece hp hu hr hx hb hk he)
  exact ⟨i,hi,r,t,h,hr'.symm ▸ hz _ (List.prefix_append ..) i hi hh⟩

end Credit
end VASS.Linear.Ledger
