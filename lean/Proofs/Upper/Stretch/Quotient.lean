import Proofs.Upper.Stretch.Bare
import Proofs.Upper.Annihilator.Room

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear
open scoped Classical
noncomputable section

variable {d M R N D E : ℕ} {x y : Stocking d} {s t : Chain d} {A B : Model d}

namespace Stretch

def count (M D x : ℕ) := (x - Panel.floor M)/D

def rest (M D x : ℕ) := min x (Panel.floor M) + (x - Panel.floor M)%D

theorem identify (M D x : ℕ) :
    (x : ℤ) - (D : ℤ)*count M D x = rest M D x := by
  have he := Nat.mod_add_div (x - Panel.floor M) D
  unfold rest count
  rw [← Nat.cast_mul]
  omega

theorem budget : 2^(R+M) ≤ 2^(R+(2*M+2)) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem rest_size (h : Period M R D x) (i : Fin d) :
    rest M D (x i) ≤ 2^(R+(2*M+2)) := by
  by_cases hd : D = 0
  · have he := identify M D (x i)
    rw [hd,Nat.cast_zero,zero_mul,sub_zero] at he
    rw [hd,← Int.ofNat_inj.mp he]
    exact (h.2 hd i).trans budget
  have hm := Nat.mod_lt (x i - Panel.floor M) (Nat.pos_of_ne_zero hd)
  have he : 2^M ≤ Panel.floor M := (Nat.le_add_right _ _).trans Panel.floors
  have h₁ := (hm.le.trans h.1).trans he
  apply (Nat.add_le_add (min_le_right _ _) h₁).trans
  rw [← mul_two,Panel.floor,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem permit {y z : Stocking d}
    (h : ∀ i, (y i : ℤ) - (D : ℤ)*z i = (x i : ℤ) - (D : ℤ)*count M D (x i)) :
    Panel.Allows M D x y := by
  constructor
  · intro i
    have he := h i
    rw [identify,rest,← Nat.cast_mul] at he
    omega
  · intro i
    refine ⟨(z i : ℤ) - count M D (x i),?_⟩
    rw [mul_sub]
    have := h i
    omega

end Stretch

theorem Panel.Allows.exact_end (h : Panel.Allows M 0 x y) : y = x := by
  ext i
  have := h.2 i
  simpa [sub_eq_zero] using this

end
end VASS.Ordinary.Raw.Terminal
