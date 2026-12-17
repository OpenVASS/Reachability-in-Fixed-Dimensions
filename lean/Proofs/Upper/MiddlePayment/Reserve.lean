import Statements.MiddlePayment
import Proofs.Upper.PaySmall.Theorem

/-! Deduct the loan on the omitted coordinates only. On these
coordinates the same reserve also pays for the small changes.
On the other coordinates the supply provides the reserve. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Middle

variable {a₀ a₁ b₀ b₁ : List (Stock d)} {h : Stock d}



theorem outside (ho : ∀ i ∈ T \ R, expense (w++p++q) i + z i ≤ x i) :
    Paid (T \ R) (x-z-expense (p++q)) w := by
  apply FreeOrder.paid
  intro i hi
  have he := ho i hi
  rw [List.append_assoc,expense_append,Pi.add_apply] at he
  rw [Pi.sub_apply,Pi.sub_apply]
  have hn := (neg_le_abs (w.sum i)).trans (abs_sum w i)
  linarith only [he,hn]

theorem cover (hu : Paid R x w) (hz : ∀ i ∈ R, z i = 0)
    (ho : Paid (T \ R) (x-z-expense (p++q)) w) : Paid T (x-z) w := by
  intro t ht i hi
  by_cases hr : i ∈ R
  · rw [Pi.sub_apply,hz _ hr,sub_zero]
    exact hu _ ht i hr
  have he := ho _ ht i (Finset.mem_sdiff.mpr ⟨hi,hr⟩)
  rw [Pi.sub_apply] at he
  exact he.trans (add_le_add (sub_le_self _ (expense_nonneg (p++q) i)) le_rfl)

theorem funded (h₀ : Paid R x (w++a₀++b₀))
    (h₁ : Paid (T \ R) (x-z-expense (p++q)) (w++a₀++b₀))
    (hp : Paid T z r) (ha : Together a₀ r a₁)
    (hg : ∀ i ∈ R \ D, expense (p++q) i ≤ r.sum i) :
    Paid (T \ D) (x+(w++a₁).sum-expense p-expense q) b₀ := by
  intro u hu i hi
  obtain ⟨ht,hd⟩ := Finset.mem_sdiff.mp hi
  by_cases hr : i ∈ R
  · have hl := h₀.last u hu i hr
    have hm := hg i (Finset.mem_sdiff.mpr ⟨hr,hd⟩)
    simp only [List.sum_append,ha.total,expense_append,Pi.add_apply,Pi.sub_apply] at hl hm ⊢
    linarith only [hl,hm]
  have hl := h₁.last u hu i (Finset.mem_sdiff.mpr ⟨ht,hr⟩)
  have hm := hp.finish ht
  simp only [List.sum_append,ha.total,expense_append,Pi.add_apply,Pi.sub_apply] at hl hm ⊢
  linarith only [hl,hm]

theorem carried (hd : D ⊆ R) (hr : R ⊆ T) (hz : ∀ i ∈ R, z i = 0)
    (hp : Paid T z r) (ha : Together a₀ r a₁)
    (hc : ∀ k : ℕ, ∀ i ∈ D, 0 ≤ (x+(w++a₀).sum) i +
      (b₀.take k).sum i + p.sum i + (q.take k).sum i) :
    ∀ k : ℕ, ∀ i ∈ D, 0 ≤ (x+(w++a₁).sum) i +
      (b₀.take k).sum i + p.sum i + (q.take k).sum i := by
  intro k i hi
  have hh := hc k i hi
  have hh' := hp.finish (hr (hd hi))
  rw [Pi.add_apply,hz _ (hd hi)] at hh'
  simp only [List.sum_append,ha.total,Pi.add_apply] at hh ⊢
  linarith only [hh,hh']

end Middle
end VASS.Linear.Ledger
