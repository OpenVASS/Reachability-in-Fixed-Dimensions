import Proofs.Upper.AdvanceRays.Form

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

abbrev Tests (d n : ℕ) := (Fin (n+1) × Fin d) ⊕ (Fin n × Fin d)

theorem tests_card (d n : ℕ) : Fintype.card (Tests d n) ≤ 2*((n+1)*d) := by
  simp only [Tests,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,two_mul]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ _))

noncomputable def signed (a : J → ℤ) (w : J → ℝ) :=
  if evaluate a w < 0 then -a else a

theorem signed_eval (a : J → ℤ) (w z : J → ℝ) :
    evaluate (signed a w) z = if evaluate a w < 0 then -evaluate a z else evaluate a z := by
  unfold signed
  split <;> simp [evaluate,Finset.sum_neg_distrib]

noncomputable def matrix (T : Finset (Fin d)) (A : Form d J)
    (L : List (Form d J)) (w : J → ℝ) : Tests d L.length → J → ℤ
  | .inl (k,i) => if i ∈ T then (A+(L.take k).sum) i else 0
  | .inr (k,i) => signed (L.get k i) w

omit [Fintype J] in
theorem fits_sum (h : ∀ F ∈ L, Fits M F) : Fits (L.length*M) L.sum := by
  induction L with
  | nil => simp [Fits]
  | cons F L ih =>
    have ht := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    intro i j
    exact (Int.natAbs_add_le ..).trans
      (Nat.add_le_add (h _ List.mem_cons_self i j) (ht i j))

theorem matrix_fits (T : Finset (Fin d)) (ha : Fits M A) (hl : ∀ F ∈ L, Fits M F)
    (w : J → ℝ) : Fits ((L.length+1)*M) (matrix T A L w) := by
  rintro (⟨k,i⟩|⟨k,i⟩) j
  · rw [matrix]
    split
    · have h : ∀ F ∈ A::L.take k.val, Fits M F := by
        intro F hF
        rcases List.mem_cons.mp hF with rfl|hF
        · exact ha
        exact hl _ ((List.take_prefix ..).subset hF)
      have hm := fits_sum h i j
      rw [List.sum_cons,List.length_cons] at hm
      exact hm.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (List.take_prefix _ _).length_le))
    simp
  · have hm := (hl _ (List.get_mem L k) i j).trans (Nat.le_mul_of_pos_left M (Nat.succ_pos L.length))
    rw [matrix,signed]
    split <;> simpa using hm

theorem cut_eval (A : Form d J) (L : List (Form d J)) (w : J → ℝ) (k : ℕ) (i : Fin d) :
    evaluate ((A+(L.take k).sum) i) w =
      value A w i + ((word L w).take k).sum i := by
  change value (A+(L.take k).sum) w i = _
  rw [form_add,sum_word,Pi.add_apply,word,word,List.map_take]

theorem matrix_paid (hw : ∀ j, 0 ≤ w₀ j) (hp : Paid T (value A w₀) (word L w₀)) :
    Weak (matrix T A L w₀) w₀ := by
  refine ⟨hw,?_⟩
  rintro (⟨k,i⟩|⟨k,i⟩)
  · rw [matrix]
    split
    · rw [cut_eval]
      exact hp _ (List.take_prefix ..) _ (by assumption)
    simp [evaluate]
  rw [matrix,signed_eval]
  split <;> linarith

end Ray
end VASS.Linear.Ledger
