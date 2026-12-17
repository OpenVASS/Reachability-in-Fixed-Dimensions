import Proofs.Upper.AdvanceSupport.First
import Proofs.Upper.AdvanceSupport.Mix

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

namespace Advance

theorem idle (ha : Assigned f C cs p) (hp : Paid T x p) (hb : ∀ i ∈ T, 0 ≤ b i)
    (ds : List X) : Advance f C T b x cs ds p (ds.map fun _ => 0) p := by
  exact ⟨Assigned.zero ..,ha,Paid.zeros _ hb,by simpa,by simp,
    by rw [expense_append,expense_zero,zero_add]⟩

theorem gain (h : Advance f C T b 0 cs ds p r t) (hi : i ∈ T) : 0 ≤ r.sum i := by
  simpa using h.tail.start hi

theorem move_prefix (hs : Greedy.Uses f S cs) (hf : Greedy.Full f S ds)
    (ha : Assigned f C cs (u++q)) (hp : Paid T 0 (u++q)) (hb : FreeOrder T b u) :
    ∃ r t, Advance f C T b 0 cs ds (u++q) r t ∧ r.sum = u.sum := by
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

theorem phase (hs : Greedy.Uses f S cs) (hf : Greedy.Full f S ds)
    (ha : Assigned f C cs p) (hp : Paid T 0 p) (hz : Separated T p)
    (he : ∀ i ∈ T, expense p i ≤ B) (hr : R ⊆ T)
    (hb : ∀ i ∈ T, 0 ≤ b i) (hk : ∀ i ∈ T \ R, B ≤ b i) (hn : Touches R p) :
    ∃ i ∈ R, ∃ r t, Advance f C T b 0 cs ds p r t ∧ 1 ≤ r.sum i := by
  obtain ⟨u,v,q,rfl,hu,i,hi,hh⟩ := hn.first
  obtain ⟨r,t,h,hr'⟩ := move_prefix hs hf ha hp (first_free hp hu hr hb hk he)
  exact ⟨i,hi,r,t,h,hr'.symm ▸ hz _ (List.prefix_append ..) i (hr hi) hh⟩

end Advance
end VASS.Linear.Ledger
