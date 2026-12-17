import Proofs.Upper.AdvanceRays.Small
import Proofs.Upper.AdvanceRays.Variables

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}

namespace Ray

variable [Fintype J] {A A' : Form d J} {L : List (Form d J)} {w₀ w' z₀ : J → ℝ}

theorem combine (hc : Conic (Small (matrix T A L w₀) B) w₀)
    (ha : ∀ z, (∀ j, 0 ≤ z j) → Assigned f C cs (word L z)) :
    Blend f C T ((L.length+1)*B) cs (value A w₀) (word L w₀) := by
  let P (z : J → ℝ) := Weak (matrix T A L w₀) z ∧
    Blend f C T ((L.length+1)*B) cs (value A z) (word L z)
  have base (z) (h : Small (matrix T A L w₀) B z) : P z :=
    ⟨h.weak,.small (ha _ h.1) (small_plan h)⟩
  suffices P w₀ from this.2
  apply hc.induction (Q := P)
  · exact base 0 ⟨fun _ => le_rfl,fun _ => ⟨0,Nat.zero_le _,by rw [evaluate_zero,Nat.cast_zero]⟩⟩
  rintro z y a hz ⟨hy,by'⟩ ha'
  have h := weak_scale hz.weak ha'
  have hs := Blend.scale ha' (base z hz).2
  rw [← value_scale,← word_scale] at hs
  exact ⟨weak_add h hy,(value_add A (a • z) y).symm ▸
    Blend.add hs by' (word_add _ _ _) (expense_add h hy)⟩

end Ray

theorem advance_rays : AdvanceRays := by
  intro d X I f C T M cs x p hc hp hx ht
  obtain ⟨J,fJ,A,L,w,hJ,hL,hA,hl,hw,rfl,rfl,ha⟩ := Ray.represent hc hp hx
  let k := (cs.length+1)*d
  let B := box (k+2*k) (2*k) ((cs.length+1)*(M+1))
  have he : Fintype.card (Ray.Tests d L.length) ≤ 2*k := by
    rw [hL]
    exact Ray.tests_card d cs.length
  have hs : Conic (Ray.Small (Ray.matrix T A L w) B) w := by
    apply Ray.rows (Ray.matrix_fits _ hA hl w) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      _ (Ray.matrix_paid hw ht)
    exact box_mono (Nat.add_le_add hJ he) he (by rw [hL])
  have h := Ray.combine hs ha
  rw [hL] at h
  exact h

end VASS.Linear.Ledger
