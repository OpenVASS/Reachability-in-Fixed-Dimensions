import Proofs.Generator.Fractions
import Proofs.Transfers
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Cast.Order

/-!
Rational bookkeeping for the four counters m,t,p,Y. A property holds
on multiples if it holds on every positive multiple of some fixed
positive integer. This filter is used twice, with separate witnesses
for compiling rational instructions and for choosing an exact run.
-/

namespace VASS.Gen

def Multiples (P : ℕ → Prop) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 0 < k → d ∣ k → P k

namespace Multiples

variable {P Q : ℕ → Prop}

theorem all (h : ∀ k, 0 < k → P k) : Multiples P :=
  ⟨1,by decide,fun k hk _ => h k hk⟩

theorem mono (h : Multiples P) (f : ∀ k, 0 < k → P k → Q k) : Multiples Q := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun k hk hd => f k hk (h k hk hd)⟩

theorem and (h : Multiples P) (g : Multiples Q) : Multiples (fun k => P k ∧ Q k) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  exact ⟨u*v,Nat.mul_pos hu hv,fun k hk hd =>
    ⟨h k hk (dvd_trans (dvd_mul_right _ _) hd),g k hk (dvd_trans (dvd_mul_left _ _) hd)⟩⟩

theorem pick (h : Multiples P) : ∃ k, 0 < k ∧ P k := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,h _ hu dvd_rfl⟩

theorem large (h : Multiples P) (m : ℕ) : ∃ k, m < k ∧ P k := by
  obtain ⟨u,hu,h⟩ := h
  have he := Nat.le_mul_of_pos_left (m+1) hu
  exact ⟨_,he,h _ (by omega) (dvd_mul_right _ _)⟩

theorem integral {r : ℚ} (h : 0 ≤ r) :
    Multiples (fun k => ∃ j : ℕ, (k : ℚ) * r = j) := by
  refine ⟨r.den,r.den_pos,?_⟩
  rintro _ _ ⟨u,rfl⟩
  refine ⟨u * r.num.toNat,?_⟩
  have he : (r.num.toNat : ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  rw [Nat.cast_mul,Nat.cast_mul,he]
  have hd : (0:ℚ) < r.den := by exact_mod_cast r.den_pos
  have h' := (div_eq_iff hd.ne').mp (Rat.num_div_den r)
  rw [h'];ring

end Multiples

abbrev Bank := ℚ × ℚ × ℚ × ℚ

namespace Bank

abbrev m (a : Bank) := a.1
abbrev t (a : Bank) := a.2.1
abbrev park (a : Bank) := a.2.2.1
abbrev amt (a : Bank) := a.2.2.2

def scale (a : Bank) := a.m + a.t + a.park

def OK (a : Bank) : Prop := 0 ≤ a.m ∧ 0 ≤ a.t ∧ 0 ≤ a.park ∧ 0 ≤ a.amt

theorem OK.scale_nn {a : Bank} (h : a.OK) : 0 ≤ a.scale :=
  add_nonneg (add_nonneg h.1 h.2.1) h.2.2.1

theorem ext {a b : Bank} (hm : a.m = b.m) (ht : a.t = b.t)
    (hp : a.park = b.park) (hy : a.amt = b.amt) : a = b :=
  Prod.ext hm (Prod.ext ht (Prod.ext hp hy))

@[simp] theorem m_add (a b : Bank) : (a+b).m = a.m + b.m := rfl
@[simp] theorem t_add (a b : Bank) : (a+b).t = a.t + b.t := rfl
@[simp] theorem park_add (a b : Bank) : (a+b).park = a.park + b.park := rfl
@[simp] theorem amt_add (a b : Bank) : (a+b).amt = a.amt + b.amt := rfl
@[simp] theorem m_mul (x : ℚ) (a : Bank) : (x • a).m = x * a.m := rfl
@[simp] theorem t_mul (x : ℚ) (a : Bank) : (x • a).t = x * a.t := rfl
@[simp] theorem park_mul (x : ℚ) (a : Bank) : (x • a).park = x * a.park := rfl
@[simp] theorem amt_mul (x : ℚ) (a : Bank) : (x • a).amt = x * a.amt := rfl

theorem OK.mul {a : Bank} {x : ℚ} (h : a.OK) (hx : 0 ≤ x) : OK (x • a) :=
  ⟨mul_nonneg hx h.1,mul_nonneg hx h.2.1,mul_nonneg hx h.2.2.1,mul_nonneg hx h.2.2.2⟩

theorem scale_add (a b : Bank) : (a+b).scale = a.scale + b.scale := by
  simp only [scale,m_add,t_add,park_add];ring

theorem scale_mul (x : ℚ) (a : Bank) : (x • a).scale = x * a.scale := by
  simp only [scale,m_mul,t_mul,park_mul];ring

end Bank

def flow (u : Bank) : Action Bank := fun a b => b = a + u ∧ b.OK

def liquid (D : ℕ) (x : Vec Unit) : ℚ := x () / (D : ℚ)
abbrev BLoc := Unit ⊕ Unit ⊕ Unit ⊕ Unit
def bankRead (D : ℕ) : Vec BLoc → Bank :=
  pairRead (liquid D) (pairRead (liquid D) (pairRead (liquid D) (liquid D)))

theorem bankRead_ok (D : ℕ) (x) : (bankRead D x).OK := by
  simp only [Bank.OK,Bank.m,Bank.t,Bank.park,Bank.amt,bankRead,pairRead,liquid]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

variable {X : Type} {V : (X → ℕ) → Prop}

def changeBy (t : ℚ) : Action ℚ := fun a b => b = a + t ∧ 0 ≤ b

theorem write_plus {D : ℕ} (hD : 0 < D) {n : X → ℕ} (hn : Arithmetic V n) :
    Writes V (liquid D) (fun x => changeBy (n x / (D : ℚ))) := by
  apply (put_write hn).refine (g := fun a => a / (D : ℚ))
  intro x
  constructor
  · rintro a _ rfl
    simp only [Nat.cast_add,changeBy,add_div]
    exact ⟨trivial,by positivity⟩
  · rintro a b ⟨e,_⟩
    exact ⟨a+n x,rfl,by simp [e,add_div]⟩

theorem write_minus {D : ℕ} (hD : 0 < D) {n : X → ℕ} (hn : Arithmetic V n) :
    Writes V (liquid D) (fun x => changeBy (-(n x / (D : ℚ)))) := by
  apply (take_write hn).refine (g := fun a => a / (D : ℚ))
  intro x
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  constructor
  · intro a b h
    change a = b + n x at h
    subst a
    simp only [Nat.cast_add,changeBy,add_div]
    exact ⟨by ring,by positivity⟩
  · rintro a b ⟨e,h⟩
    have le : n x ≤ a := by
      have hh : (n x : ℚ) / D ≤ a / (D:ℚ) := by linarith
      exact_mod_cast (div_le_div_iff_of_pos_right hd).mp hh
    refine ⟨a - n x,(Nat.sub_add_cancel le).symm,?_⟩
    rw [Nat.cast_sub le,sub_div,e,sub_eq_add_neg]

theorem write_change (u : ℚ) :
    Multiples (fun D => Writes V (liquid D) (fun _ => changeBy u)) := by
  rcases le_total 0 u with h | h
  · apply (Multiples.integral h).mono
    rintro D hD ⟨j,hj⟩
    have hd : (0:ℚ) < D := by exact_mod_cast hD
    have he : u = j / (D:ℚ) := (eq_div_iff hd.ne').mpr (by rw [mul_comm,hj])
    rw [he]
    exact write_plus hD (.const _)
  · apply (Multiples.integral (neg_nonneg.mpr h)).mono
    rintro D hD ⟨j,hj⟩
    have hd : (0:ℚ) < D := by exact_mod_cast hD
    have he : -u = j / (D:ℚ) := (eq_div_iff hd.ne').mpr (by rw [mul_comm,hj])
    have e : u = -(j / (D:ℚ)) := by rw [← he,neg_neg]
    rw [e]
    exact write_minus hD (.const _)

theorem flow_iff (u a b : Bank) : flow u a b ↔
    (changeBy u.m ⊗ₐ changeBy u.t ⊗ₐ changeBy u.park ⊗ₐ changeBy u.amt) a b := by
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨⟨rfl,h.1⟩,⟨rfl,h.2.1⟩,⟨rfl,h.2.2.1⟩,rfl,h.2.2.2⟩
  · rintro ⟨⟨e,h⟩,⟨f,i⟩,⟨g,j⟩,k,l⟩
    exact ⟨Bank.ext e f g k,h,i,j,l⟩

theorem write_flow (u : Bank) :
    Multiples (fun D => Writes V (bankRead D) (fun _ => flow u)) := by
  have h := (write_change (V := V) u.m).and ((write_change (V := V) u.t).and
    ((write_change (V := V) u.park).and (write_change (V := V) u.amt)))
  exact h.mono fun _ _ ⟨a,b,c,d⟩ => (a.tensor (b.tensor (c.tensor d))).congr
    fun _ x y => (flow_iff _ _ _).symm

end VASS.Gen
