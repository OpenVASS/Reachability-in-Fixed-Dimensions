import Statements.Protection
import Proofs.Upper.Residual.Theorem
import Proofs.Upper.Multiple.Inventory

namespace VASS.Ordinary.Travel.Pricing

variable {d L M H R E W D m n q : ℕ} {I J K : Type}
  {t : Term d I J} {b T : ℝ} {w : List (Arc d)}
  {bs cs zs : List (List (Arc d))}

open Raw.Plane

variable [Fintype I]

theorem Protected.now (h : Protected t b T W D m bs) (hm : m ≤ D) :
    -T ≤ W * t.credit b m bs.flatten := by
  have he : bs.flatten.Subperm (copies bs.flatten 1) := by
    rw [copies_succ,copies_zero,List.append_nil]
  simpa using h 1 le_rfl (by simpa using hm) bs (List.Subset.refl _) he

theorem Protected.delete (h : Protected t b T W D m bs) (hs : cs.Subperm bs) :
    Protected t b T W D m cs := by
  intro q hq hd zs hi hz
  exact h _ hq hd zs (hi.trans hs.subset) (hz.trans (sub_copies hs.flatten _))

theorem Protected.repeat (h : Protected t b T W D m bs) (hn : 1 ≤ n) :
    Protected t b (n*T) W D (n*m) (repeatList bs n) := by
  intro q hq hd zs hi hz
  rw [repeatList.flatten,copies_mul] at hz
  rw [← Nat.mul_assoc] at hd
  have he := h _ (Nat.mul_pos hq hn) hd zs (hi.trans (repeatList.subset _ _)) hz
  rw [Nat.cast_mul,mul_assoc,Nat.mul_assoc] at he
  exact he

theorem Term.credit_copies (t : Term d I J) (b : ℝ) (m : ℕ) (w : List (Arc d)) (q : ℕ) :
    t.credit b (q*m) (copies w q) = q * t.credit b m w :=
  reserve_copies ..

theorem Term.gain_copies (t : Term d I J) (m : ℕ) (w : List (Arc d)) (q : ℕ) :
    t.gain (q*m) (copies w q) = q * t.gain m w := by
  simp only [Term.gain,value,readings_copies,dotProduct_smul,smul_eq_mul,Nat.cast_mul]
  ring

theorem Term.credit_perm (t : Term d I J) (b : ℝ) (m : ℕ) {u : List (Arc d)} (hw : u.Perm w) :
    t.credit b m u = t.credit b m w := reserve_perm _ _ _ _ _ hw

end VASS.Ordinary.Travel.Pricing
