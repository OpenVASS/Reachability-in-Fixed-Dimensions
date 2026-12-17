import Proofs.Generator.Initial

/-!
Physical matching. Each match credits two copies of ν to the debit
counter, since the consumer uses restoring pairs of tests. Restricting
the scale debit to m is sufficient after the optional gather.
-/

namespace VASS.Gen

open Action

def budget (n z : ℕ) := nu n + (nu n+1)*z

theorem price_mul (n z : ℕ) :
    (base n z:ℚ)*price (blank n ++ [0]) 0 z = (budget n z:ℚ) := by
  rw [initial_price]
  unfold theta base budget nu
  push_cast
  field_simp
  ring

theorem need {n h z : ℕ} {a : Bank} (ha : Valid (blank n ++ [0]) h z a) :
    (budget n z:ℚ)*a.scale ≤ (base n z:ℚ)*a.amt := by
  rw [← price_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := ha.2
  rw [Prices.flat_slack] at he
  exact (mul_le_mul_of_nonneg_right (price_le_h (by simp) _ _) ha.1.scale_nn).trans
    (sub_nonneg.mp he)

theorem need_eq {n z : ℕ} {a : Bank} (ha : Tight (blank n ++ [0]) 0 z a) :
    (budget n z:ℚ)*a.scale = (base n z:ℚ)*a.amt := by
  have he := ha.1.2
  rw [Prices.flat_slack] at he
  rw [← price_mul,mul_assoc,sub_eq_zero.mp he]

def remove (n D : ℕ) : Bank := (-((nu n:ℚ)/D),0,0,-((↑(nu n+1:ℕ):ℚ)/D))

def matching (n D : ℕ) : Action Core :=
  ((put (2*nu n) ⊗ₐ keep ⊗ₐ keep) ⊗ₐ fibre (fun _ => flow (remove n D))).star

variable {X : Type} {V : (X → ℕ) → Prop}

theorem matching_code {D : ℕ} (hD : 0 < D) (n : ℕ) :
    Writes V (coreRead n D) (fun _ => matching n D) := by
  have hi := credit hD (V := V) (.const 0)
  have hb : Writes V (bankRead D) (fun _ => flow (remove n D)) := by
    apply ((write_minus hD (.const (nu n))).tensor (hi.tensor (hi.tensor
      (write_minus hD (.const (nu n+1)))))).congr
    intro i a b
    rw [flow_iff]
    simp only [remove,Bank.m,Bank.t,Bank.park,Bank.amt,Nat.cast_zero]
  exact (((put_fixed _).tensor (idle.tensor Writes.skip)).tensor (store_all hb n)).star

theorem matching_sound {n D : ℕ} (hD : 0 < D) {u v : Triple} {l d : Digits} {a b : Bank}
    (h : matching n D (u,l,a) (v,d,b)) (ha : Form n 0 (u,l,a))
    (hd : d = blank n) (hb : b.amt = 0) {C : ℕ} (hc : (D:ℚ)*b.scale = C) :
    2*budget n (argument v)*C ≤ v.1 := by
  obtain ⟨j,hj⟩ := star_iff.mp h
  rw [tensor_rep,fibre.rep,tensor_rep,tensor_rep,put_rep,keep_rep] at hj
  obtain ⟨⟨he,h₁,h₂⟩,hl,g⟩ := hj
  change v.1 = u.1 + 2*nu n*j at he
  have hz : argument u = argument v := congrArg₂ Nat.add h₁ h₂
  have hv : Valid (blank n ++ [0]) u.1 (argument v) a := by
    rw [← hz,← hd,← (show l = d from hl)];exact ha.2
  have hg : b = a + (j:ℚ) • remove n D := flow_rep g
  have hd' : (0:ℚ) < D := by exact_mod_cast hD
  have hs : (D:ℚ)*a.scale = C+(nu n:ℚ)*j := by
    rw [← hc,hg,Bank.scale_add,Bank.scale_mul]
    simp only [remove,Bank.scale,Bank.m,Bank.t,Bank.park,add_zero]
    field_simp
    ring
  have hy : (D:ℚ)*a.amt = ((nu n:ℚ)+1)*j := by
    rw [hg,Bank.amt_add,Bank.amt_mul] at hb
    change a.amt + (j:ℚ)*(-((↑(nu n+1:ℕ):ℚ)/D)) = 0 at hb
    rw [Nat.cast_succ] at hb
    field_simp at hb
    linarith
  have hle := mul_le_mul_of_nonneg_left (need hv) hd'.le
  rw [mul_left_comm (D:ℚ),mul_left_comm (D:ℚ) (base n (argument v):ℚ),hs,hy] at hle
  have bound : budget n (argument v)*C ≤ nu n*j := by
    have e : (budget n (argument v):ℚ)*C ≤ (nu n:ℚ)*j := by
      unfold base budget at *
      push_cast at hle ⊢
      linarith
    exact_mod_cast e
  rw [he,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem matching_full {n D z : ℕ} {a b : Bank} {j : ℕ} (ha : a.OK) (hb : b.OK)
    (e : b = a + (j:ℚ) • remove n D) :
    matching n D ((0,z,0),blank n,a) ((2*nu n*j,z,0),blank n,b) := by
  rw [matching,star_iff]
  refine ⟨j,?_⟩
  rw [tensor_rep,fibre.rep,tensor_rep,tensor_rep,put_rep,keep_rep]
  exact ⟨⟨(Nat.zero_add _).symm,rfl,rfl⟩,rfl,((Full.flow _).rep _) ha hb e⟩

/-- An arithmetic progression of exact outputs can meet any prescribed
capacity threshold. The numerator is positive, so each sufficiently
large multiple works. -/
theorem integral_large {P : ℕ → Prop} (hp : Multiples P) {r : ℚ} (hr : 0 < r) (m : ℕ) :
    ∃ k c : ℕ, P k ∧ m ≤ c ∧ (k:ℚ)*r = c := by
  obtain ⟨d,hd,h⟩ := hp
  obtain ⟨k,hk,hk',c,hc⟩ := (Multiples.and (show Multiples (fun k => d ∣ k) from
    ⟨d,hd,fun _ _ h => h⟩) (Multiples.integral hr.le)).pick
  have hc' : 0 < c := by
    have he : (0:ℚ) < c := hc ▸ mul_pos (by positivity) hr
    exact_mod_cast he
  refine ⟨(m+1)*k,(m+1)*c,h _ (by positivity) (dvd_mul_of_dvd_right hk' _),
    by have := Nat.le_mul_of_pos_right (m+1) hc';omega,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,hc]

end VASS.Gen
