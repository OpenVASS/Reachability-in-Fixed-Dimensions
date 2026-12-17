import Statements.AccessGrowth
import Proofs.Upper.NativeGrowth.Elementary

/-! The degree of a polynomial is itself bounded by a fixed power
of W. Keeping these two levels separate makes substitution explicit. -/

namespace VASS.Ordinary.Travel

variable {N W M h k e a b c d L V n m X Y l z : ℕ} {P : Limits}


theorem Thin.full (hW : 2 ≤ W) (h : ℕ) : Thin W h (W^(2^h)) := ⟨hW,le_rfl⟩

theorem Thin.subst (ha : Thin M h a) (hm : Thin N k M) : Thin N (k+h) a := by
  refine ⟨hm.base,ha.size.trans ?_⟩
  rw [pow_add (2 : ℕ),pow_mul]
  exact Nat.pow_le_pow_left hm.size _

structure Poly (W N h a : ℕ) : Prop where
  native : 2 ≤ W
  expanded : 2 ≤ N
  size : a ≤ N^(W^(2^h))

namespace Poly

theorem bound (hW : 2 ≤ W) (hN : 2 ≤ N) (he : a ≤ N^W) : Poly W N 0 a := by
  exact ⟨hW,hN,by simpa using he⟩

theorem base (hW : 2 ≤ W) (hN : 2 ≤ N) : Poly W N 0 N :=
  bound hW hN (Nat.le_self_pow (by omega) _)

theorem constant (hW : 2 ≤ W) (hN : 2 ≤ N) (ha : a ≤ W) : Poly W N 0 a :=
  bound hW hN (ha.trans ((Nat.le_succ _).trans ((pow_two_ge _).trans
    (Nat.pow_le_pow_left hN _))))

theorem lower (ha : Poly W N h a) (he : b ≤ a) : Poly W N h b :=
  ⟨ha.native,ha.expanded,he.trans ha.size⟩

theorem by_degree (hN : 2 ≤ N) (he : Thin W h e) (ha : a ≤ N^e) : Poly W N h a :=
  ⟨he.base,hN,ha.trans (Nat.pow_le_pow_right (by omega) he.size)⟩

theorem mono (ha : Poly W N h a) (he : h ≤ k) : Poly W N k a :=
  by_degree ha.expanded ((Thin.full ha.native h).mono he) ha.size

theorem one (ha : Poly W N h a) : Poly W N 0 1 :=
  (base ha.native ha.expanded).lower (by have := ha.expanded;omega)

theorem two (ha : Poly W N h a) : Poly W N 0 2 :=
  (base ha.native ha.expanded).lower ha.expanded

theorem mul (ha : Poly W N h a) (hb : Poly W N k b) :
    Poly W N (max h k + 1) (a*b) := by
  apply by_degree ha.expanded ((Thin.full ha.native h).add (Thin.full hb.native k))
  rw [pow_add]
  exact Nat.mul_le_mul ha.size hb.size

theorem add (ha : Poly W N h a) (hb : Poly W N k b) :
    Poly W N (max h k + 1) (a+b) := by
  have hu := ha.mono (le_max_left h k)
  have hv := hb.mono (le_max_right h k)
  have ht := Thin.full ha.native (max h k)
  have hW := ha.native
  have hN := ha.expanded
  apply by_degree ha.expanded ((ht.add ht).mono (by omega))
  rw [pow_add]
  apply (Nat.add_le_add hu.size hv.size).trans
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ (ha.expanded.trans (Nat.le_self_pow (by positivity) _))

theorem inc (ha : Poly W N h a) : Poly W N (h+1) (a+1) :=
  (ha.add ha.one).mono (by omega)

theorem pow (ha : Poly W N h a) (hb : Thin W k b) :
    Poly W N (max h k + 1) (a^b) := by
  apply by_degree ha.expanded ((Thin.full ha.native h).mul hb)
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha.size _

theorem subst (ha : Poly W M h a) (hm : Poly W N k M) :
    Poly W N (max k h + 1) a :=
  (hm.pow (Thin.full ha.native h)).lower ha.size

end Poly

end VASS.Ordinary.Travel
