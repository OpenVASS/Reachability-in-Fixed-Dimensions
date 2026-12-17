import Proofs.Upper.LogTraversal.Credit

namespace VASS.Ordinary.Raw.Dyadic

open Rounding
variable {d k F m D N r s a b j M U E : ℕ} {G T W w u v : List (Arc d)}
    {x y : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {t : ℕ → ℕ}

structure Setup (G : List (Arc d)) (x y : Config d) (S : Finset (Fin d))
    (i : Fin d) (T W : List (Arc d)) (C : I → List (Arc d)) (n : I → ℕ)
    (k F m D N : ℕ) (t : ℕ → ℕ) : Prop where
  pos : 0 < k
  updates : BoundUpdates G k
  carrier : Carrier G x.pc i C T k
  path : Walk G x.pc W y.pc
  size : W.length ≤ k
  cycles : ∀ l, SimpleCycle G (C l)
  lengths : single C ≤ k
  amount : total C n ≤ 2^m
  balance : ∀ l, (y.stock l : ℤ) = x.stock l + (N : ℤ)*effect T l + volume C n l + effect W l
  initial : t 0 = 0
  last : t N = D
  period : 0 < D
  step : ∀ j, j < N → t j ≤ t (j+1) ∧ t (j+1) ≤ D
  interpolation : ∀ a b, depth k F ≤ min a b → 2^m ≤ F*max a b →
    ∀ j, j < N → (D*4 + drift D N j (t j) + (t (j+1)-t j)*2^m)*(k*k) ≤ (D-t j)*a + t j*b
  funds : ∀ l ∈ S, reserve k F ≤ min (x.stock l) (y.stock l) ∧
    (l = i ∧ effect T l = 0 ∨ 2^m ≤ F*max (x.stock l) (y.stock l))

def position (T : List (Arc d)) (C : I → List (Arc d)) (n : I → ℕ) (D j r : ℕ)
    (l : Fin d) : ℤ := (j : ℤ)*effect T l + volume C (cum D n r) l

namespace Setup

variable (h : Setup G x y S i T W C n k F m D N t)
include h

theorem error (r : ℕ) (l : Fin d) :
    ((D : ℤ)*volume C (cum D n r) l - (r : ℤ)*volume C n l).natAbs ≤ D*(k*k) := by
  apply le_trans (Rounding.interpolation D r k C n l h.period ?_)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.lengths)
  intro z
  obtain ⟨_,hz⟩ := (h.cycles z).1
  exact effect_bound hz.subset l k (fun _ h' => h.updates _ h' _)

theorem path_bound (l : Fin d) : (effect W l).natAbs ≤ k*k :=
  (effect_bound h.path.subset l k (fun _ h' => h.updates _ h' _)).trans
    (Nat.mul_le_mul_right _ h.size)

theorem constant (hl : l ∈ S) (hz : effect T l = 0) (hr : r ≤ D) (j : ℕ) :
    (k : ℤ) ≤ x.stock l + position T C n D j r l := by
  have he := h.balance l
  rw [hz,mul_zero,add_zero] at he
  rw [position,hz,mul_zero,zero_add]
  exact unchanged h.period hr he (h.error ..) h.pos (h.path_bound l) (h.funds _ hl).1

theorem variable_cost (hl : l ∈ S) (hf : 2^m ≤ F*max (x.stock l) (y.stock l))
    (hj : j < N) (hc : w.length = T.length + total C (take D n (t j) (t (j+1)))) :
    ((w.length*k : ℕ) : ℤ) ≤ x.stock l + position T C n D j (t j) l := by
  have ha := h.carrier.length
  have hb := (effect_bound h.carrier.tour.1.subset l k (fun _ h' => h.updates _ h' _)).trans
    (Nat.mul_le_mul_right _ ha)
  have hd : depth k F ≤ min (x.stock l) (y.stock l) :=
    (Nat.le_add_right ..).trans (h.funds _ hl).1
  obtain ⟨he,hr⟩ := h.step _ hj
  have hw := interval_cost h.period he ha h.lengths h.amount hc h.pos
  rw [position,← add_assoc]
  exact linear_credit h.period (he.trans hr) (h.balance l) (h.error ..) hb (h.path_bound l)
    (enough hw (h.interpolation _ _ hd hf j hj))

end Setup
end VASS.Ordinary.Raw.Dyadic
