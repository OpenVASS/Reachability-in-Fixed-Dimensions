import Proofs.Upper.EditGrid.Mesh
import Proofs.Upper.PriceIntervals.Label

/-! One variable for each interval of cuts on a free site, and
a further variable for the offset on each site. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}

open VASS.Ordinary.Travel.Pricing.Span

abbrev Var (I : Type) := I ⊕ (I × ℕ)

noncomputable def tag (T : ℕ → Finset I) (i : I) := label fun t => i ∉ T t

noncomputable def slot (T : ℕ → Finset I) (t : ℕ) (i : I) : Var I :=
  .inr (i,tag T i t)

theorem tag_mono (T : ℕ → Finset I) (i : I) : Monotone (tag T i) :=
  label_mono _

theorem slot_same (ht : i ∈ T t) : slot T t i = slot T (t+1) i := by
  have he : tag T i t = tag T i (t+1) := label_edge.mpr (not_not.mpr ht)
  rw [slot,slot,he]

theorem cut_mono (hp : p.Box T K) (h : t ≤ r) (he : tag T i t = tag T i r) :
    p.cut r i ≤ p.cut t i := by
  induction r,h using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have ht : i ∈ T r := not_not.mp (of_label_eq he hr (Nat.lt_succ_self r))
    exact (hp.order r i ht).trans (ih (he.trans (label_edge.mpr (not_not.mpr ht)).symm))

noncomputable def extend (T : ℕ → Finset I) (p : Rates I J) (K D : ℕ) (n : ℕ) :
    Var I → Grid K D
  | .inl i => code K D (p.offset (n/2) i)
  | .inr (i,k) =>
    let t := (n+1)/2
    if tag T i t < k then ⊤
    else if tag T i t = k then code K D (p.cut t i) else ⊥

theorem extend_decreasing (hp : p.Box T K) (D : ℕ) : Antitone (extend T p K D) := by
  intro a b h v
  rcases v with i|⟨i,k⟩
  · exact code_mono K D (hp.decreasing (Nat.div_le_div_right h) i)
  · have ht : (a+1)/2 ≤ (b+1)/2 := by omega
    have he := tag_mono T i ht
    simp only [extend]
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> first
      | exact bot_le
      | exact le_top
      | omega
      | exact code_mono K D (cut_mono hp ht (by omega))

theorem extend_left (T : ℕ → Finset I) (p : Rates I J) (K D t : ℕ) (i : I) :
    extend T p K D (2*t) (slot T t i) = code K D (p.cut t i) := by
  simp [extend,slot,show (2*t+1)/2 = t by omega]

theorem extend_right (T : ℕ → Finset I) (p : Rates I J) (K D t : ℕ) (i : I) :
    extend T p K D (2*t+1) (slot T (t+1) i) = code K D (p.cut (t+1) i) := by
  simp [extend,slot,show (2*t+1+1)/2 = t+1 by omega]

theorem extend_offset (T : ℕ → Finset I) (p : Rates I J) (K D t : ℕ) (i : I) :
    extend T p K D (2*t) (.inl i) = code K D (p.offset t i) := by
  simp [extend,show 2*t/2 = t by omega]

variable [Fintype I]

noncomputable def active (T : ℕ → Finset I) (t : ℕ) : Finset (Var I) :=
  univ.image Sum.inl ∪ univ.image (slot T t) ∪ univ.image (slot T (t+1))

theorem active_width (T : ℕ → Finset I) (t : ℕ) :
    (active T t).card ≤ 3 * Fintype.card I := by
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le).trans ?_)
  simp only [card_univ]
  omega

@[simp] theorem offset_active (T : ℕ → Finset I) (t : ℕ) (i : I) :
    Sum.inl i ∈ active T t :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))

theorem left_active (T : ℕ → Finset I) (t : ℕ) (i : I) :
    slot T t i ∈ active T t :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

theorem right_active (T : ℕ → Finset I) (t : ℕ) (i : I) :
    slot T (t+1) i ∈ active T t :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem mem_active {k : ℕ} : Sum.inr (i,k) ∈ active T t ↔ tag T i t = k ∨ tag T i (t+1) = k := by
  simp [active,slot]

theorem interval {b : ℕ} {v : Var I} (hl : t ≤ r) (hr : r ≤ b)
    (ht : v ∈ active T t) (hb : v ∈ active T b) : v ∈ active T r := by
  rcases hl.eq_or_lt with rfl|hlt
  · exact ht
  rcases v with i|⟨i,k⟩
  · exact offset_active ..
  rw [mem_active] at ht hb ⊢
  have h₁ := tag_mono T i (Nat.le_succ t)
  have h₂ := tag_mono T i hlt
  have h₃ := tag_mono T i hr
  have h₄ := tag_mono T i (Nat.le_succ b)
  simp only [Nat.succ_eq_add_one] at h₁ h₂ h₄
  omega

end VASS.Linear.Edit
