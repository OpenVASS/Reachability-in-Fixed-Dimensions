import Statements.Budgets
import Proofs.Upper.Padding

/-! Three nested bounded loops multiply their counts. The running
estimate need not increase, because the proof uses a monotone majorant. -/

namespace VASS.Budget

open Function Ordinary

variable {R S : Estimate} {t k a b c i j n x y z : ℕ}

def Paid (k a t : ℕ) (R : Estimate) : Prop :=
  ∀ ⦃x y z⦄, R x y → x ≤ z → t ≤ z → y ≤ (F k)^[a] z

theorem grow (k a x : ℕ) : x ≤ (F k)^[a] x :=
  iterate_nat_le (le_F k) (Nat.zero_le a) x

theorem iter_index (h : i ≤ j) (a x : ℕ) : (F i)^[a] x ≤ (F j)^[a] x := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (F_index h _).trans (F_mono _ ih)

theorem iter_both (h : i ≤ j) (ha : a ≤ b) (hx : x ≤ z) :
    (F i)^[a] x ≤ (F j)^[b] z :=
  (iter_index h a x).trans ((iterate_nat_mono (F_mono j) a hx).trans
    (iterate_nat_le (le_F j) ha z))

theorem Paid.more (h : Paid k a t R) (he : a ≤ b) : Paid k b t R :=
  fun _ _ z e hx ht => (h e hx ht).trans (iterate_nat_le (le_F k) he z)

theorem Paid.round {f : ℕ → ℕ} (h : Paid k b t R)
    (g : Paid k a t (fun x y => y ≤ f x)) : Paid k (a+b+a) t (round f R) := by
  rintro x y z ⟨u,v,hu,hv,he⟩ hx ht
  have h₁ := g hu hx ht
  have h₂ := h hv h₁ (ht.trans (grow _ _ _))
  have h₃ := g he h₂ (ht.trans ((grow _ _ _).trans (grow _ _ _)))
  rw [iterate_add_apply,iterate_add_apply]
  exact h₃

theorem Paid.rounds (h : Paid k a t R) (n : ℕ) : Paid k (a*n) t (Rounds R n) := by
  intro x y z e
  induction e generalizing z with
  | done => exact fun hx _ => hx.trans (grow _ _ _)
  | @step n x u y e₁ _ ih =>
    intro hx ht
    rw [Nat.mul_succ,iterate_add_apply]
    exact ih (h e₁ hx ht) (ht.trans (grow _ _ _))

theorem Paid.loops (h : Paid k a t R) (n : ℕ) :
    Paid k (a*n*n*n) t (loops R n) := ((h.rounds n).rounds n).rounds n

theorem block_paid (hk : 3 ≤ k) (b t : ℕ) :
    Paid k b t (fun x y => y ≤ block b x) :=
  fun _ _ _ he hx _ => he.trans (iter_both hk le_rfl hx)

theorem elementary_paid (hk : 2 ≤ k) (hb : b ≤ t) (hc : c ≤ t) :
    Paid k (b+2) t (fun x y => y ≤ elementary b (c+x)) := by
  intro x y z he hx ht
  apply he.trans
  unfold elementary
  rw [iterate_add_apply]
  apply iter_both hk le_rfl
  have h₁ : c+x ≤ F 2 z := F_two_add (hc.trans ht) hx
  have h₂ : b ≤ F 2 z := (hb.trans ht).trans (le_F _ _)
  exact (F_two_add h₁ h₂).trans (iter_index hk 2 z)

theorem plain_paid (hk : 2 ≤ k) (hb : b ≤ t) :
    Paid k (b+2) t (fun x y => y ≤ elementary b x) := by
  simpa only [Nat.zero_add] using elementary_paid hk hb (Nat.zero_le t)

end VASS.Budget
