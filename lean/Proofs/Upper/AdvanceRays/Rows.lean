import Statements.AdvanceRays
import Proofs.Upper.RealRays.Theorem
import Proofs.Upper.Box.Slacks

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}

namespace Ray

variable [Fintype I] [Fintype J] {w : I → ℝ} {A : J → I → ℤ}

def Weak (A : J → I → ℤ) (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∀ j, 0 ≤ evaluate (A j) w

def Small (A : J → I → ℤ) (B : ℕ) (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∀ j, ∃ n : ℕ, n ≤ B ∧ evaluate (A j) w = n

omit [Fintype J] in
theorem Small.weak (h : Small A B w) : Weak A w := by
  refine ⟨h.1,fun j => ?_⟩
  obtain ⟨n,_,he⟩ := h.2 j
  rw [he]
  exact Nat.cast_nonneg _

theorem rows (hf : Fits M A) (hm : 1 ≤ M)
    (hb : box (Fintype.card I + Fintype.card J) (Fintype.card J) M ≤ B)
    (h : Weak A w) : Conic (Small A B) w := by
  classical
  let z := Sum.elim w (fun j => evaluate (A j) w)
  have hz : RealKernel (slacks A) z := by
    refine ⟨Sum.rec h.1 h.2,?_⟩
    intro j
    simp [evaluate,z,Fintype.sum_sum_type,slacks,ite_mul]
  have hs : Fits M (slacks A) := by
    rintro j (k|k)
    · exact hf j k
    · simp only [slacks,Sum.elim_inr]
      split <;> simp [hm]
  have hc := (real_rays _ _ _ hs).mp hz
  apply hc.induction (Q := fun w' => Conic (Small A B) (fun i => w' (.inl i)))
    (Conic.zero _)
  rintro _ y a ⟨v,hv,hb',_,rfl⟩ hy ha
  have hx : Small A B (fun i => (v (.inl i) : ℝ)) := by
    rw [Fintype.card_sum] at hb'
    refine ⟨fun _ => Nat.cast_nonneg _,fun j => ⟨_,(hb' (.inr j)).trans hb,?_⟩⟩
    have he := sub_eq_zero.mp ((read_slacks A j v).symm.trans (hv j))
    simpa [evaluate,read] using congrArg (Int.cast : ℤ → ℝ) he
  exact ((Conic.single hx).scale ha).add hy

end Ray
end VASS.Linear.Ledger
