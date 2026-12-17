import Proofs.Upper.AdvanceRays.Signs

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

theorem small_height (h : Small (matrix T A L w₀) B w') (hu : u <+: word L w') (hi : i ∈ T) :
    ∃ n : ℕ, n ≤ B ∧ value A w' i + u.sum i = n := by
  have hk : u.length ≤ L.length := by simpa [word] using hu.length_le
  obtain ⟨n,hn,he⟩ := h.2 (.inl (⟨u.length,Nat.lt_succ_of_le hk⟩,i))
  refine ⟨n,hn,?_⟩
  rw [matrix,if_pos hi,cut_eval] at he
  rw [List.prefix_iff_eq_take.mp hu]
  exact he

theorem small_change (h : Small (matrix T A L w₀) B w') (he : A' ∈ L) (i : Fin d) :
    |value A' w' i| ≤ B := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp he
  obtain ⟨n,hn,h'⟩ := h.2 (.inr (k,i))
  rw [matrix] at h'
  change |evaluate _ _| ≤ _
  rw [abs_signed (weak_sign h.weak (List.get_mem L k) i),h']
  exact_mod_cast hn

theorem expense_bound (h : ∀ v ∈ p, |v i| ≤ B) :
    expense p i ≤ ((p.length * B : ℕ) : ℝ) := by
  induction p with
  | nil => simp
  | cons v p ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm,Nat.cast_add,expense_cons,Pi.add_apply]
    exact add_le_add (h _ List.mem_cons_self) (ih fun _ he => h _ (List.mem_cons_of_mem _ he))

theorem small_plan (h : Small (matrix T A L w₀) B w') :
    SmallPlan T ((L.length+1)*B) (value A w') (word L w') := by
  constructor
  · intro u hu i hi
    obtain ⟨n,hn,he⟩ := small_height h hu hi
    exact ⟨n,hn.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),he⟩
  intro i
  have hl : (word L w').length ≤ L.length+1 := by simp [word]
  apply le_trans _ (Nat.cast_le.mpr (Nat.mul_le_mul_right B hl))
  apply expense_bound
  intro v hv
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hv
  exact small_change h hF _

end Ray
end VASS.Linear.Ledger
