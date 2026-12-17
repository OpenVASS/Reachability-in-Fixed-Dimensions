import Proofs.Generator.Bank

/-!
A full group moves a fixed vector whenever both endpoints are legal.
A star can thus move any nonnegative rational multiple after dilation.
All actual repetitions in the realizing run have natural multiplicities.
-/

namespace VASS.Gen

open Action

def Dilation (k : ℕ) (a : Bank) : Bank := (k:ℚ) • a

def Bulk (P : Action Bank) (a b : Bank) : Prop :=
  Multiples (fun k => P (Dilation k a) (Dilation k b))

theorem Bulk.seq {P Q : Action Bank} {a b c} (h : Bulk P a b) (g : Bulk Q b c) :
    Bulk (P.seq Q) a c :=
  (Multiples.and h g).mono fun _ _ e => ⟨_,e.1,e.2⟩

theorem Bulk.id (a : Bank) : Bulk Eq a a := Multiples.all fun _ _ => rfl

theorem Bulk.left {P Q : Action Bank} {a b} (h : Bulk P a b) : Bulk (P.alt Q) a b :=
  Multiples.mono h fun _ _ he => .inl he
theorem Bulk.right {P Q : Action Bank} {a b} (h : Bulk Q a b) : Bulk (P.alt Q) a b :=
  Multiples.mono h fun _ _ he => .inr he

theorem scaled_ok (k : ℕ) {a : Bank} (ha : a.OK) : (Dilation k a).OK :=
  ha.mul (Nat.cast_nonneg _)

def Full (P : Action Bank) (u : Bank) : Prop :=
  ∀ ⦃a b⦄, Bank.OK a → Bank.OK b → b = a + u → P a b

private theorem between {a u v t s : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ a + s*u)
    (ht : 0 ≤ t) (h : t ≤ s) (hv : v = t * u) : 0 ≤ a + v := by
  rcases le_total 0 u with hu | hu
  · rw [hv]
    positivity
  · rw [hv]
    linarith [mul_le_mul_of_nonpos_right h hu]

theorem Bank.between {a u v : Bank} {t s : ℚ} (ha : a.OK) (hb : (a + s • u).OK)
    (ht : 0 ≤ t) (h : t ≤ s) (hv : v = t • u) : (a+v).OK := by
  subst v
  exact ⟨Gen.between ha.1 hb.1 ht h rfl,Gen.between ha.2.1 hb.2.1 ht h rfl,
    Gen.between ha.2.2.1 hb.2.2.1 ht h rfl,Gen.between ha.2.2.2 hb.2.2.2 ht h rfl⟩

namespace Full

variable {P Q : Action Bank} {u v : Bank}

theorem flow (u : Bank) : Full (Gen.flow u) u := fun _ _ _ h e => ⟨e,h⟩

theorem seq (h : Full P u) (g : Full Q v)
    (safe : ∀ a : Bank, a.OK → Bank.OK (a+(u+v)) → Bank.OK (a+u)) :
    Full (P.seq Q) (u+v) := by
  rintro a _ ha hb rfl
  have hc := safe a ha hb
  exact ⟨_,h ha hc rfl,g hc hb (add_assoc ..).symm⟩

theorem rep (h : Full P u) (n : ℕ) : Full (P.rep n) ((n:ℚ) • u) := by
  induction n with
  | zero =>
    simp only [Action.rep,Nat.cast_zero,zero_smul]
    exact fun _ _ _ _ he => by rw [he,add_zero]
  | succ n ih =>
    rintro a _ ha hb rfl
    have le : (1:ℚ) ≤ ↑(n+1) := by exact_mod_cast n.succ_pos
    have hc := Bank.between ha hb zero_le_one le (one_smul ℚ u).symm
    refine ⟨_,h ha hc rfl,ih hc hb ?_⟩
    rw [Nat.cast_succ,add_smul,one_smul,add_comm ((n:ℚ) • u),add_assoc]

theorem bounded (h : Full P u) (n : ℕ) : Full (P.bounded n) ((n:ℚ) • u) :=
  fun _ _ ha hb he => ⟨n,le_rfl,h.rep n ha hb he⟩

theorem bulk (h : Full P u) {a b : Bank} {s : ℚ}
    (ha : a.OK) (hb : b.OK) (hs : 0 ≤ s) (e : b = a + s • u) : Bulk P.star a b := by
  apply (Multiples.integral hs).mono
  rintro k _ ⟨n,hn⟩
  apply Action.star_iff.mpr
  refine ⟨n,h.rep n (scaled_ok k ha) (scaled_ok k hb) ?_⟩
  rw [e,Dilation,smul_add,smul_smul,hn]
  rfl

end Full

/-- A price vector for the three scale slots. The associated invariant
compares Y with this linear form. -/
structure Prices where
  m : ℚ
  t : ℚ
  p : ℚ

namespace Prices

def flat (r : ℚ) : Prices := ⟨r,r,r⟩

def due (P : Prices) (a : Bank) := P.m*a.m + P.t*a.t + P.p*a.park
def slack (P : Prices) (a : Bank) := a.amt - P.due a

theorem due_add (P : Prices) (a b : Bank) : P.due (a+b) = P.due a + P.due b := by
  simp only [due,Bank.m_add,Bank.t_add,Bank.park_add];ring

theorem slack_add (P : Prices) (a b : Bank) : P.slack (a+b) = P.slack a + P.slack b := by
  rw [slack,slack,slack,due_add,Bank.amt_add];ring

theorem flat_due (r : ℚ) (a : Bank) : (flat r).due a = r*a.scale := by
  simp only [flat,due,Bank.scale];ring

theorem flat_slack (r : ℚ) (a : Bank) : (flat r).slack a = a.amt - r*a.scale := by
  rw [slack,flat_due]

theorem mono {P Q : Prices} (hm : Q.m ≤ P.m) (ht : Q.t ≤ P.t) (hp : Q.p ≤ P.p)
    {a : Bank} (ha : a.OK) : P.slack a ≤ Q.slack a := by
  apply sub_le_sub_left
  unfold due
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hm ha.1)
    (mul_le_mul_of_nonneg_right ht ha.2.1)) (mul_le_mul_of_nonneg_right hp ha.2.2.1)

end Prices

structure Safe (P : Action Bank) (A B : Prices) : Prop where
  run : ∀ ⦃a b⦄, P a b → Bank.OK a →
    Bank.OK b ∧ b.scale ≤ a.scale ∧ A.slack a ≤ B.slack b

namespace Safe

variable {P Q : Action Bank} {A B C : Prices}

theorem seq (h : Safe P A B) (g : Safe Q B C) : Safe (P.seq Q) A C := by
  constructor
  rintro a b ⟨x,e,f⟩ ha
  obtain ⟨hx,hs,hh⟩ := h.run e ha
  obtain ⟨hb,ht,hg⟩ := g.run f hx
  exact ⟨hb,ht.trans hs,hh.trans hg⟩

theorem alt (h : Safe P A B) (g : Safe Q A B) : Safe (P.alt Q) A B := by
  constructor
  rintro _ _ (e | e)
  · exact h.run e
  · exact g.run e

theorem star (h : Safe P A A) : Safe P.star A A := by
  constructor
  intro a b e ha
  induction e with
  | refl => exact ⟨ha,le_rfl,le_rfl⟩
  | tail _ step ih =>
    obtain ⟨hb,hs,he⟩ := h.run step ih.1
    exact ⟨hb,hs.trans ih.2.1,ih.2.2.trans he⟩

theorem weaken {A' B' : Prices} (h : Safe P A B)
    (hin : ∀ a : Bank, a.OK → A'.slack a ≤ A.slack a)
    (hout : ∀ b : Bank, b.OK → B.slack b ≤ B'.slack b) : Safe P A' B' := by
  constructor
  intro a b e ha
  obtain ⟨hb,hs,he⟩ := h.run e ha
  exact ⟨hb,hs,(hin a ha).trans (he.trans (hout b hb))⟩

theorem update {u : Bank} (hs : u.scale ≤ 0) (hp : 0 ≤ A.slack u) :
    Safe (flow u) A A := by
  constructor
  rintro a _ ⟨rfl,h⟩ _
  rw [Bank.scale_add,Prices.slack_add]
  exact ⟨h,by linarith,by linarith⟩

end Safe

end VASS.Gen
