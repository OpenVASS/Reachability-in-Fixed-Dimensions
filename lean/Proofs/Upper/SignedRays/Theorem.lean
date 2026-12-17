import Proofs.Upper.SignedRays.Pick

/-! Apply the signed decomposition to the two positions x and −y.
The selected generator therefore preserves every equality on R,
while differing by at least one on some coordinate in D. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N M E : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

namespace Pair

variable {C₀ : Stock d → Prop}

def signed (P : Stock d → Prop) (b : Bool) (v : Stock d) :=
  P (if b then v else -v)

theorem columns (hc : ∀ v, C₀ v → ∃ a : Fin d → ℤ, (∀ j, (a j).natAbs ≤ M) ∧ liftRow a = v) :
    SmallColumns (signed C₀) M := by
  intro b v hv
  cases b with
  | true => exact hc _ hv
  | false =>
    obtain ⟨a,ha,he⟩ := hc (-v) hv
    refine ⟨-a,fun j => by simpa using ha j,?_⟩
    rw [← neg_neg v,← he]
    ext j
    simp [liftRow]

theorem forward (h : Conic C₀ v) : Conic (signed C₀ true) v := h

theorem reverse (h : Conic C₀ v) : Conic (signed C₀ false) (-v) := by
  apply h.induction (Q := fun w => Conic (signed C₀ false) (-w))
  · rw [neg_zero]; exact .zero _
  intro w y a hw hy ha
  rw [neg_add,← smul_neg]
  exact ((Conic.single (P := signed C₀ false) (x := -w) (by simpa [signed] using hw)).scale ha).add hy

theorem back (h : Conic (signed C₀ false) v) : Conic C₀ (-v) := by
  apply h.induction (Q := fun w => Conic C₀ (-w))
  · rw [neg_zero]; exact .zero _
  intro w y a hw hy ha
  rw [neg_add,← smul_neg]
  exact ((Conic.single (P := C₀) (x := -w) hw).scale ha).add hy

theorem neg_variation (v : Stock d) : variation (-v) = variation v := by
  ext j; simp [variation]

theorem unpack {Q : Bool → Stock d → Prop}
    (h : List.Forall₂ (fun a v => Q (id a) v) [true,false] p) :
    ∃ x y, p = [x,y] ∧ Q true x ∧ Q false y := by
  obtain ⟨x,u,hx,hu,rfl⟩ := List.forall₂_cons_left_iff.mp h
  obtain ⟨y,l,hy,hl,rfl⟩ := List.forall₂_cons_left_iff.mp hu
  obtain rfl := List.forall₂_nil_left_iff.mp hl
  exact ⟨x,y,rfl,hx,hy⟩

end Pair

open Pair

theorem integral_pair : IntegralPair := by
  obtain ⟨c,hc⟩ := signed_rays
  refine ⟨c,?_⟩
  rintro d M C P R D v w hm hs ht hv hw hp hq hr ⟨i,hi,hd⟩
  have ha : Assigned id (signed C) [true,false] [v,-w] :=
    .cons (forward hv) (.cons (reverse hw) .nil)
  have h := hc d 2 M id (signed C) [true,false] _ (Pair.columns hm) le_rfl ha
  have he : SignedBlend.Passes id (signed P) [true,false] [v,-w] :=
    .cons hp (.cons (by simpa [signed] using hq) .nil)
  have h₁ : ∀ j ∈ R, [v,-w].sum j = 0 := by
    intro j hj; simp [hr j hj]
  have h₂ : [v,-w].sum i ≠ 0 := by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr hd
  have h₃ : ∀ b z (a : ℝ), 0 < a → Conic (signed C b) z →
      signed P b (a • z) → signed P b z := by
    rintro (_|_) z a ha hz hp'
    · exact hs _ _ ha (back hz) (by simpa [signed] using hp')
    exact hs _ _ ha hz hp'
  have h₄ : ∀ b x y, Conic (signed C b) x → Conic (signed C b) y →
      variation (x+y) = variation x + variation y →
      signed P b (x+y) → signed P b x ∧ signed P b y := by
    rintro (_|_) x y hx hy hh hp'
    · apply ht (-x) (-y) (back hx) (back hy)
      · rw [← neg_add,neg_variation,neg_variation,neg_variation,hh]
      rwa [← neg_add]
    exact ht _ _ hx hy hh hp'
  obtain ⟨p,ha,hp',hz,hr',hd',hb⟩ := h.pick h₃ h₄ he h₁ h₂
  obtain ⟨x,y,rfl,hx,hy⟩ := unpack (Q := fun b => Conic (signed C b)) ha
  cases hp' with
  | cons px hp' =>
    cases hp' with
    | cons py =>
      refine ⟨x,-y,hx,back hy,px,py,hz _ List.mem_cons_self,
        (hz y (by simp)).neg,?_,⟨i,hi,?_⟩,?_⟩
      · intro j hj
        simpa [eq_neg_iff_add_eq_zero] using hr' j hj
      · simpa using hd'
      simpa only [travel,expense_cons,neg_variation] using hb

end VASS.Linear.Ledger
