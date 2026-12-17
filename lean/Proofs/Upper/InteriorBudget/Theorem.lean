import Proofs.Upper.InteriorBudget.Add

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}
    {g : ℕ → Prop} {f : ℕ → ℝ} {Q : Finset Span}

theorem Follows.grid (hx : Follows X G s U) (hs : s.good) (hp : P ⊆ G.roots s U)
    (hc : G.calm s P X.rate T) (hd : 0 < δ) :
    ∃ g : ℕ → Prop, ((s.parts g).card : ℝ) ≤ 2 + P.card * T / δ ∧
      ∀ r ∈ s.parts g, G.calm r P X.rate δ := by
  let f (t : ℕ) := ∑ i ∈ P, X.rate i t
  let z (_ : ℕ) : Prop := False
  have hle (a) (ha : a ∈ s.times) (t) (ht : t ∈ s.times) (hl : a ≤ t) (i) (hi : i ∈ P) :
      X.rate i a ≤ X.rate i t := hx.root_le (hp hi) ha ht hl
  have hv : s.rising z f := fun a ha _ =>
    sum_le_sum (hle _ (link_left ha) _ (link_right ha) (Nat.le_succ a))
  have hf : s.calm z f (P.card*T) := by
    intro a ha t ht _
    rw [show f a - f t = ∑ i ∈ P, (X.rate i a - X.rate i t) from (sum_sub_distrib ..).symm]
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=P)
      fun i hi => hc i hi _ ha _ ht ((Layout.mem_roots.mp (hp hi)).2.eq ha ht))
  refine ⟨tighten z f δ,?_,?_⟩
  · have h := hs.jump_fee (g:=fun _ => 1) hd hv hf (fun _ _ h => h)
      (fun _ _ _ => rfl) zero_le_one
    simpa [fee] using h
  intro r hr i hi a ha t ht _
  obtain ⟨_,hu,hw,_⟩ := mem_parts.mp hr
  have ha' := hu.times ha
  have ht' := hu.times ht
  rcases le_total a t with h|h
  · exact (sub_nonpos.mpr (hle _ ha' _ ht' h i hi)).trans hd.le
  have he := tightened s z f hd _ ha' _ ht' (hw.eq ha ht)
  unfold f at he
  rw [← sum_sub_distrib] at he
  exact le_trans (single_le_sum (f:=fun j => X.rate j a - X.rate j t)
    (fun j hj => sub_nonneg.mpr (hle _ ht' _ ha' h j hj)) hi) he

theorem interior_budget : InteriorBudget := by
  intro d I J K O _ _ _ X G s U A b E hx
  exact ⟨fun _ hd => hx.interior_sum hd E,fun _ hr hg _ hv hn =>
    hx.bill_interior hr hg hv hn E,fun _ hp _ _ hc hd =>
      hx.toFollows.grid hx.good hp hc hd⟩

end VASS.Ordinary.Travel.Pricing
