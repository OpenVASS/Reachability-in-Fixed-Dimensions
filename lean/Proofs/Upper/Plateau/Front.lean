import Statements.Plateau
import Proofs.Upper.PartialAdvance.Theorem

/-! Different singleton tests can use different advances on the same
sections. Averaging them preserves feasibility at each physical site. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Shelf

variable {G : ℕ} {ms : List X}


def Front (d n M G : ℕ) : Prop :=
  ∀ {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
    (T : Finset (Fin d)) (cs ds : List X) (x : Stock d) (p : List (Stock d)),
    SmallColumns C M → cs.length ≤ n → Greedy.Uses f S cs →
    Greedy.Complete f S T.card ds → Assigned f C cs p → Paid T x p →
    ∃ r t, Advance f C T x x cs ds p r t ∧
      ∀ i ∈ T, ∀ u, u <+: p → x i + u.sum i ≤ G * (x+r.sum) i

theorem halves (p : List (Stock d)) :
    Together (scaled (1/2) p) (scaled (1/2) p) p := by
  induction p with
  | nil => exact .nil
  | cons x p ih =>
    have h := Together.cons (x := (1/2 : ℝ) • x) (y := (1/2 : ℝ) • x) ih
    rw [← add_smul,show (1/2 : ℝ) + 1/2 = 1 by norm_num,one_smul] at h
    exact h

theorem average (h : Advance f C T x x cs ds p r₁ t₁)
    (g : Advance f C T x x cs ds p r₂ t₂) :
    ∃ r t, Advance f C T x x cs ds p r t ∧
      (∀ i ∈ T, (x+r₁.sum) i ≤ 2 * (x+r.sum) i) ∧
      ∀ i ∈ T, (x+r₂.sum) i ≤ 2 * (x+r.sum) i := by
  have ha : (0 : ℝ) ≤ 1/2 := by norm_num
  have he : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  obtain ⟨r,t,h',h₀⟩ := Credit.combine (h.scale ha) (g.scale ha) (halves p)
    (by rw [expense_scaled ha,← add_smul,he,one_smul])
  rw [← add_smul,he,one_smul] at h'
  have hr := h₀.total
  rw [sum_scaled,sum_scaled] at hr
  refine ⟨r,t,h',?_,?_⟩
  · intro i hi
    have hn := g.supply.finish hi
    simp only [hr,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hn ⊢
    linarith only [hn]
  · intro i hi
    have hn := h.supply.finish hi
    simp only [hr,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hn ⊢
    linarith only [hn]

theorem gather (ha : ∃ r t, Advance f C T x x cs ds p r t)
    (hs : ∀ i ∈ T, ∃ r t, Advance f C T x x cs ds p r t ∧
      ∀ u, u <+: p → x i + u.sum i ≤ G * (x+r.sum) i)
    (hr : R ⊆ T) :
    ∃ r t, Advance f C T x x cs ds p r t ∧
      ∀ i ∈ R, ∀ u, u <+: p → x i + u.sum i ≤ (G:ℝ) * 2^R.card * (x+r.sum) i := by
  induction R using Finset.induction with
  | empty =>
    obtain ⟨r,t,h⟩ := ha
    exact ⟨r,t,h,by simp⟩
  | @insert j R hj ih =>
    obtain ⟨r₁,t₁,h,hg⟩ := hs j (hr (Finset.mem_insert_self ..))
    obtain ⟨r₂,t₂,g,hk⟩ := ih ((Finset.subset_insert ..).trans hr)
    obtain ⟨r,t,h',a,b⟩ := average h g
    refine ⟨r,t,h',?_⟩
    intro i hi u hu
    have ht := hr hi
    rw [Finset.card_insert_of_notMem hj,pow_succ,← mul_assoc,mul_assoc]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · apply (hg u hu).trans
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
        (a _ ht) (h.supply.finish ht) (by positivity)
    exact (hk i hi u hu).trans (mul_le_mul_of_nonneg_left (b i ht) (by positivity))

theorem gather_all (ha : ∃ r t, Advance f C T x x cs ds p r t)
    (hs : ∀ i ∈ T, ∃ r t, Advance f C T x x cs ds p r t ∧
      ∀ u, u <+: p → x i + u.sum i ≤ G * (x+r.sum) i) :
    ∃ r t, Advance f C T x x cs ds p r t ∧
      ∀ i ∈ T, ∀ u, u <+: p → x i + u.sum i ≤ ((G*2^d : ℕ):ℝ) * (x+r.sum) i := by
  obtain ⟨r,t,h,hg⟩ := gather ha hs (Finset.Subset.refl T)
  refine ⟨r,t,h,fun i hi u hu => (hg i hi u hu).trans ?_⟩
  have ht : T.card ≤ d := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) ht) (by positivity)) (h.supply.finish hi)

theorem front :
    ∃ c, ∀ d n M : ℕ, let E := Ordinary.elementary c (d+n+M)
      2 ≤ E ∧ Front d n M (E*E*2^d) := by
  obtain ⟨c,hc⟩ := partial_advance
  refine ⟨c,fun d n M => ?_⟩
  intro E
  obtain ⟨hE,ha⟩ := hc d n M
  refine ⟨hE,?_⟩
  intro X I f S C T cs ds x p hm hn hu hd hp hx
  have hl (R : Finset (Fin d)) (i) (hi : i ∈ T) : ((1:ℝ) • lending T R x) i ≤ x i := by
    rw [one_smul,lending]
    split
    · exact le_rfl
    exact hx.start hi
  apply gather_all
  · obtain ⟨r,t,h,_⟩ := ha f S C T T cs ds x p 1 (Finset.Subset.refl T) hm hn hu hd hp hx
      zero_le_one le_rfl
    exact ⟨r,t,h.more (hl T)⟩
  intro i hi
  obtain ⟨r,t,h,_,_,hg⟩ := ha f S C T {i} cs ds x p 1 (Finset.singleton_subset_iff.mpr hi)
    hm hn hu hd hp hx zero_le_one le_rfl
  refine ⟨r,t,h.more (hl {i}),?_⟩
  intro u hu
  have hh := hg u hu i (Finset.mem_singleton_self i)
  simp only [one_mul,mass,Finset.sum_singleton] at hh
  apply hh.trans
  rw [Nat.cast_mul,mul_assoc,Pi.add_apply,mul_add (E:ℝ) (x i) (r.sum i),add_comm ((E:ℝ) * x i)]
  have h₁ : (1:ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_left
    (hx.start hi) h₁)) (by positivity)

end Shelf
end VASS.Linear.Ledger
