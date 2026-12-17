import Mathlib.Tactic.Ring
import Proofs.Meter

/-! A restoring test. It performs the paper's two transfers and their
reverse. The first pair can spend at most the capacity, and so can the
second. The charged variant will also be used for division in six counters.
-/

namespace VASS

abbrev qD (x : Quad) := x.1
abbrev qY (x : Quad) := x.2.1
abbrev qV (x : Quad) := x.2.2.1
abbrev qW (x : Quad) := x.2.2.2
def mass (x : Quad) := qY x + (qV x + qW x)

def swapQ (x : Quad) : Quad := (qD x,qY x,qW x,qV x)
def swapP (x : Pool) : Pool := (x.1, swapQ x.2)

theorem swapQ_inv (x : Quad) : swapQ (swapQ x) = x := rfl
theorem swapP_inv (x : Pool) : swapP (swapP x) = x := rfl
theorem mass_swap (x : Quad) : mass (swapQ x) = mass x := by
  simp [mass,swapQ,qY,qV,qW,Nat.add_comm]

variable {X : Type} {V : (X → ℕ) → Prop}

private abbrev QLoc := Unit ⊕ Unit ⊕ Unit ⊕ Unit

private def flipQ : QLoc → QLoc
  | .inr (.inr (.inl u)) => .inr (.inr (.inr u))
  | .inr (.inr (.inr u)) => .inr (.inr (.inl u))
  | a => a

private theorem flipQ_inj : Function.Injective flipQ := by
  apply Function.LeftInverse.injective (g := flipQ)
  rintro (a|a|a|a) <;> rfl

theorem swapQ_write {p : X → Action Quad} (h : Writes V read4 p) :
    Writes V read4 (fun w x y => p w (swapQ x) (swapQ y)) := by
  apply (h.map flipQ_inj).refine (g := swapQ)
  intro w
  exact ⟨fun _ _ h => h,fun _ y h => ⟨swapQ y,h,rfl⟩⟩

theorem swapP_write {p : X → Action Pool} (h : Writes V poolRead p) :
    Writes V poolRead (fun w x y => p w (swapP x) (swapP y)) := by
  let f : Unit ⊕ QLoc → Unit ⊕ QLoc := Sum.map id flipQ
  have hf : Function.Injective f := by
    apply Function.LeftInverse.injective (g := f)
    rintro (a|a|a|a|a) <;> rfl
  apply (h.map hf).refine (g := swapP)
  intro w
  exact ⟨fun _ _ h => h,fun _ y h => ⟨swapP y,h,rfl⟩⟩

/-- With k=0 each transfer debits d. With k=1 it debits d−y. -/
def J (k : ℕ) : Action Quad :=
  (take 1 ⊗ₐ keep ⊗ₐ put 1 ⊗ₐ take 1).star ;;ₐ
  (take (1+k) ⊗ₐ take 1 ⊗ₐ keep ⊗ₐ put 1).star ;;ₐ
  (take (1-k) ⊗ₐ put 1 ⊗ₐ keep ⊗ₐ take 1).star ;;ₐ
  (take 1 ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ put 1).star

theorem J_write (k : ℕ) : Writes V read4 (fun _ => J k) :=
  (take_one.tensor (idle.tensor (put_one.tensor take_one))).star.seq
    (( (take_fixed (1+k)).tensor (take_one.tensor (idle.tensor put_one))).star.seq
    (( (take_fixed (1-k)).tensor (put_one.tensor (idle.tensor take_one))).star.seq
    (take_one.tensor (idle.tensor (take_one.tensor put_one))).star))

theorem J_iff (k : ℕ) (x y : Quad) : J k x y ↔
    ∃ a b c e : ℕ, a ≤ qW x ∧ b ≤ qY x ∧ c + a ≤ qW x + b ∧ e ≤ qV x + a ∧
      qD x = qD y + (a + (1+k)*b + (1-k)*c + e) ∧
      qY x + c = qY y + b ∧ qV x + a = qV y + e ∧ qW x + b + e = qW y + a + c := by
  simp only [J,Action.seq,Action.star_iff,tensor_rep,take_rep,put_rep,keep_rep,Nat.one_mul,
    Action.tensor,put,take,keep,qD,qY,qV,qW]
  constructor
  · rintro ⟨z,⟨a,h₁,h₂,h₃,h₄⟩,t,⟨b,h₅,h₆,h₇,h₈⟩,s,⟨c,h₉,h₁₀,h₁₁,h₁₂⟩,e,h₁₃,h₁₄,h₁₅,h₁₆⟩
    exact ⟨a,b,c,e,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,c,e,ha,hb,hc,he,hd,hy,hv,hw⟩
    refine ⟨(x.1-a,x.2.1,x.2.2.1+a,x.2.2.2-a),⟨a,?_⟩,
      (x.1-a-(1+k)*b,x.2.1-b,x.2.2.1+a,x.2.2.2-a+b),⟨b,?_⟩,
      (y.1+e,y.2.1,y.2.2.1+e,y.2.2.2-e),⟨c,?_⟩,e,?_⟩
    all_goals dsimp only; exact ⟨by omega,by omega,by omega,by omega⟩

theorem J_sound {k : ℕ} (hk : k ≤ 1) {x y : Quad} (h : J k x y) :
    ∃ e : ℕ, mass x = mass y ∧
      qD x + k*qY y + e = qD y + k*qY x + 2 * mass x ∧
      qV x + qV y ≤ e ∧ qV y + qW y + qV x ≤ qV x + qW x + e ∧
      (e = 0 → qV x = 0 ∧ qY x = qY y ∧ qV x = qV y ∧ qW x = qW y) := by
  obtain ⟨a,b,c,f,ha,hb,hc,hf,hd,hy,hv,hw⟩ := (J_iff _ _ _).mp h
  refine ⟨2 * mass x - (a+b+c+f),?_⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
    simp only [mass,Nat.sub_self,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at * <;>
    omega

theorem J_full {k : ℕ} (hk : k ≤ 1) {x y : Quad} (hv : qV x = 0)
    (hy : qY x = qY y) (hv' : qV x = qV y) (hw : qW x = qW y)
    (hd : qD x = qD y + 2 * mass x) : J k x y := by
  rw [J_iff]
  refine ⟨qW x,qY x,qY x,qW x,?_⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
    simp only [mass,Nat.sub_self,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at * <;>
    omega

theorem tests_sound {r : ℕ} {x y : Quad} (h : (J 0).rep r x y) :
    mass x = mass y ∧ qD x ≤ qD y + bill r (mass x) 1 ∧
    (qD x = qD y + bill r (mass x) 1 →
      (0 < r → qV x = 0) ∧ x.2 = y.2) := by
  induction r generalizing x with
  | zero =>
    change x = y at h
    subst x
    simp [bill]
  | succ r ih =>
    obtain ⟨z,h,hz⟩ := h
    obtain ⟨e,hm,hd,_,_,he⟩ := J_sound (by decide) h
    obtain ⟨hm',hd',he'⟩ := ih hz
    rw [← hm] at hd' he'
    rw [show bill (r+1) (mass x) 1 = bill r (mass x) 1 + 2 * mass x by unfold bill; ring]
    simp only [Nat.zero_mul,Nat.add_zero] at hd
    refine ⟨hm.trans hm',by omega,fun h => ?_⟩
    obtain ⟨ha,hb,hc,hf⟩ := he (by omega)
    exact ⟨fun _ => ha, (Prod.ext hb (Prod.ext hc hf)).trans (he' (by omega)).2⟩

theorem tests_full (r : ℕ) (d : ℕ) (a : Triple) (ha : a.2.1 = 0) :
    (J 0).rep r (d + bill r (mass (d,a)) 1,a) (d,a) := by
  induction r with
  | zero => simp [bill,Action.rep]
  | succ r ih =>
    refine ⟨(d + bill r (mass (d,a)) 1,a),J_full (by decide) ha rfl rfl rfl ?_,ih⟩
    simp only [qD,mass,qY,qV,qW,bill]
    ring

end VASS
