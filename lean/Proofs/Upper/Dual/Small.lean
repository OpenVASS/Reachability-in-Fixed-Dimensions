import Proofs.Upper.Dual.Identity
import Proofs.Upper.Minors.Terminal

/-! Bound a strict witness using minors of the original coefficient
array. A slack is zero on an equality and positive on a strict row. -/

namespace VASS.Linear

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {L : J → I → ℤ} {O : T → I → ℤ} {δ : ℕ}

omit [Fintype I] [Fintype J] in
theorem MinorBound.slacks [DecidableEq J] {A : J → I → ℤ} (h : MinorBound A δ) :
    MinorBound (slacks A) δ := by
  intro n r c
  let e : I ⊕ J → I ⊕ J ⊕ J := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have he : square (Linear.slacks A) r c = square (withUnits A) r (e ∘ c) := by
    ext a b
    simp only [square_apply,Function.comp_apply]
    cases c b <;> rfl
  rw [he]
  exact unit_minors _ _ h _ _ _

theorem Strict.reduce {x : I → ℕ} (h : Strict L O x) (hb : MinorBound (Sum.elim L O) δ) :
    ∃ y, Strict L O y ∧ Bounded ((Fintype.card I+(Fintype.card J+Fintype.card T))*δ) y := by
  classical
  let A := Sum.elim L O
  let w : I ⊕ J ⊕ T → ℕ := Sum.elim x (fun j => (read (A j) x).toNat)
  have hw : Kernel (slacks A) w := by
    intro j
    rw [read_slacks]
    change read (A j) x - ((read (A j) x).toNat : ℤ) = 0
    have he : 0 ≤ read (A j) x := by
      cases j with
      | inl j => exact (h.1 j).ge
      | inr j => exact (h.2 j).le
    rw [Int.toNat_of_nonneg he,sub_self]
  obtain ⟨v,hv,hs,he⟩ := (determinantal_relations _ _ hb.slacks).rays.strict w hw
  have hrow (j) : read (A j) (fun i => v (.inl i)) = v (.inr j) :=
    sub_eq_zero.mp ((read_slacks A j v).symm.trans (hv j))
  rw [Fintype.card_sum,Fintype.card_sum] at he
  refine ⟨fun i => v (.inl i),⟨fun j => ?_,fun t => ?_⟩,fun _ => he _⟩
  · have hv₀ := hs (.inr (.inl j))
    have he₀ : w (.inr (.inl j)) = 0 := by
      change (read (L j) x).toNat = 0
      rw [h.1];rfl
    have hz : v (.inr (.inl j)) = 0 := by omega
    exact (hrow (.inl j)).trans (by rw [hz,Int.natCast_zero])
  · have hw₀ : 0 < w (.inr (.inr t)) := by
      change 0 < (read (O t) x).toNat
      have := h.2 t
      omega
    have hv₀ := (hs _).mpr hw₀
    exact lt_of_lt_of_eq (by exact_mod_cast hv₀) (hrow (.inr t)).symm

theorem strict_minor : StrictMinor := by
  intro I J T _ _ _ L O δ hb d m
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨x,hx⟩ := hw.integral
    obtain ⟨y,hy,he⟩ := hx.reduce hb
    have hl := Finset.sum_le_card_nsmul Finset.univ y ((d+m)*δ) (fun i _ => he i)
    exact ⟨y,hy,by simpa only [Finset.card_univ,smul_eq_mul] using hl⟩
  · rintro ⟨x,hx,_⟩
    exact ⟨_,hx.real⟩

end VASS.Linear
