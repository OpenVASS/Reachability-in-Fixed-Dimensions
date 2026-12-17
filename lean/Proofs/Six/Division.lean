import Proofs.Tests
import Proofs.Growth
import Mathlib.Tactic.GCongr

/-!
The division round in Wang and Tan, §§9.2 and 10.2. The slots of a Quad
here are (d,s,x,t). Only the weak inequality in (68) is needed, since
our source decider rejects negative inputs at *every* budget.
-/

namespace VASS.Six

open Action

variable {X : Type} {V : (X → ℕ) → Prop}

def work (a : Quad) := qV a + qW a

def divide : Action Quad :=
  (take 1 ⊗ₐ keep) ;;ₐ
  (keep ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ put 1).star ;;ₐ
  (keep ⊗ₐ keep ⊗ₐ keep ⊗ₐ (take 3 ;;ₐ put 3)) ;;ₐ
  J 1 ;;ₐ
  (put 1 ⊗ₐ put 1 ⊗ₐ put 1 ⊗ₐ take 2).star ;;ₐ
  (fun a b => J 1 (swapQ a) (swapQ b))

theorem divide_write : Writes V read4 (fun _ => divide) :=
  (take_one.tensor Writes.skip).seq
    ((idle.tensor (idle.tensor (take_one.tensor put_one))).star.seq
    ((idle.tensor (idle.tensor (idle.tensor ((take_fixed 3).seq (put_fixed 3))))).seq
    ((J_write 1).seq ((put_one.tensor (put_one.tensor (put_one.tensor (take_fixed 2)))).star.seq
    (swapQ_write (J_write 1))))))

theorem divide_sound {a b : Quad} (h : divide a b) :
    ∃ e : ℕ, mass a = mass b ∧
      qD a + qY b + e = qD b + qY a + 4 * mass a + 1 ∧
      2 * work b ≤ work a * 2^e := by
  obtain ⟨i,⟨hd,hi⟩,j,hj,k,⟨hk₁,hk₂,hk₃,⟨w,hw,hw'⟩⟩,l,hl,m,hm,hb⟩ := h
  obtain ⟨e,he₁,he₂,he₃,he₄,_⟩ := J_sound (by decide) hl
  obtain ⟨f,hf₁,hf₂,hf₃,hf₄,_⟩ := J_sound (by decide) hb
  obtain ⟨u,hu⟩ := star_iff.mp hj
  obtain ⟨v,hv⟩ := star_iff.mp hm
  simp only [tensor_rep,put_rep,take_rep,keep_rep,Nat.one_mul] at hu hv
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hu
  obtain ⟨hv₁,hv₂,hv₃,hv₄⟩ := hv
  change a.2 = i.2 at hi
  obtain ⟨hi₁,hi'⟩ := Prod.mk.inj (show (a.2.1,a.2.2) = (i.2.1,i.2.2) from hi)
  have hi₂ := congrArg Prod.fst hi'
  have hi₃ := congrArg Prod.snd hi'
  refine ⟨e+f,?_⟩
  simp only [take,put,keep,mass,work,swapQ,qD,qY,qV,qW,Nat.one_mul] at *
  have h₁ : 2 * (b.2.2.1 + b.2.2.2) ≤ a.2.2.1 + a.2.2.2 + 2*(e+f) := by omega
  have h₂ : 2 ≤ a.2.2.1 + a.2.2.2 := by omega
  refine ⟨by omega,by omega,h₁.trans ?_⟩
  have g := Nat.mul_le_mul_left (a.2.2.1 + a.2.2.2) (pow_two_ge (e+f))
  rw [Nat.mul_add,Nat.mul_one] at g
  have h₃ := Nat.mul_le_mul_right (e+f) h₂
  omega

theorem divide_full (D s u : ℕ) (hu : 3 ≤ u) (hd : 4 * (s + 2*u) + 1 ≤ D + u) :
    divide (D,s,2*u,0) (D+u-(4*(s+2*u)+1),s+u,u,0) := by
  let c := s+2*u
  have H : 2*c + 1 ≤ D := by unfold c; omega
  refine ⟨(D-1,s,2*u,0),⟨by dsimp [take]; omega,rfl⟩,
    (D-1,s,0,2*u),?_,(D-1,s,0,2*u),
    ⟨rfl,rfl,rfl,2*u-3,?_,?_⟩,
    (D-1-2*c,s,0,2*u),?_,(D-1-2*c+u,s+u,u,0),?_,?_⟩
  · rw [star_iff]
    refine ⟨2*u,?_⟩
    simp [tensor_rep,keep_rep,put_rep,take_rep,tensor,keep,take,put]
  · change 2*u = 2*u-3+3; omega
  · change 2*u = 2*u-3+3; omega
  · refine J_full (by decide) rfl rfl rfl rfl ?_
    simp only [qD,mass,qY,qV,qW,c]
    omega
  · rw [star_iff]
    refine ⟨u,?_⟩
    simp [tensor_rep,put_rep,take_rep,tensor,take,put]
  · refine J_full (by decide) rfl rfl rfl rfl ?_
    simp only [qD,mass,qY,qV,qW,c,swapQ]
    omega

/-- The extra slot p counts the remaining divisions. -/
def rounds : Action Pool := (take 1 ⊗ₐ divide).star

theorem rounds_write : Writes V poolRead (fun _ => rounds) :=
  (take_one.tensor divide_write).star

theorem rounds_sound {a b : Pool} (h : rounds a b) (hp : b.1 = 0) :
    ∃ e : ℕ, mass a.2 = mass b.2 ∧
      qD a.2 + qY b.2 + e = qD b.2 + qY a.2 + (4 * mass a.2 + 1)*a.1 ∧
      2^a.1 * work b.2 ≤ work a.2 * 2^e := by
  obtain ⟨n,h⟩ := star_iff.mp h
  rw [tensor_rep,take_rep,Nat.one_mul] at h
  have hn : a.1 = n := by simpa [take,hp] using h.1
  rw [hn]
  have H := h.2
  clear h hn hp
  generalize a.2 = x at *
  induction n generalizing x with
  | zero =>
    change x = b.2 at H
    subst x
    exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨y,e,f⟩ := H
    obtain ⟨u,hu,h₁,h₂⟩ := divide_sound e
    obtain ⟨v,hv,h₃,h₄⟩ := ih y f
    rw [← hu] at h₃
    refine ⟨u+v,hu.trans hv,?_,?_⟩
    · rw [Nat.mul_succ]; omega
    · calc
        _ = 2 * (2^n * work b.2) := by rw [pow_succ];ring
        _ ≤ 2 * (work y * 2^v) := Nat.mul_le_mul_left _ h₄
        _ = 2 * work y * 2^v := by ring
        _ ≤ work x * 2^u * 2^v := Nat.mul_le_mul_right _ h₂
        _ = _ := by rw [pow_add];ring

theorem rounds_full (B u : ℕ) (hu : 3 ≤ u) (hB : B ≤ u) (R D s : ℕ)
    (hd : D + B = 4 * (s + 2^R*u) * R + s + R) :
    ∃ d t, rounds (R,D,s,2^R*u,0) (0,d,t,u,0) ∧
      t + u = s + 2^R*u ∧ d + B = t := by
  induction R generalizing D s with
  | zero =>
    simp only [pow_zero,Nat.one_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at *
    exact ⟨D,s,.refl,rfl,hd⟩
  | succ R ih =>
    let v := 2^R*u
    have hu' : u ≤ v := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have ev : 2^(R+1)*u = 2*v := by unfold v;rw [pow_succ'];ring
    rw [ev,Nat.mul_succ] at hd
    rw [ev]
    have hg : 4 * (s + 2*v) + 1 ≤ D + v := by omega
    let d' := D+v-(4*(s+2*v)+1)
    have h' : d' + B = 4 * (s+v+2^R*u) * R + (s+v) + R := by
      rw [show s + v + 2^R*u = s+2*v by change s+v+v = _;omega]
      unfold d'; omega
    obtain ⟨d,t,h,ht,he⟩ := ih d' (s+v) h'
    change t + u = s+v+v at ht
    exact ⟨d,t,.head (b := (R,d',s+v,v,0)) ⟨rfl,divide_full _ _ _ (by omega) hg⟩ h,
      by omega,he⟩

end VASS.Six
