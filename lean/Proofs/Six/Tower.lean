import Proofs.Six.Step

/-!
Preservation of the weak product and a backward choice of the initial
capacity for a prescribed tower. We spend the tower on the number of
tests, leaving an arbitrarily large capacity for the prime encoding.
-/

namespace VASS.Six

open Action

def valid (a : Pool) : Prop :=
  ∃ p D x, a = (p,D,0,x,0) ∧ 4 * p * x ≤ D

def exactPool (p x : ℕ) : Pool := (p,4*p*x,0,x,0)

theorem step_safe {a b : Pool} (e : step a b) (ha : valid a) : valid b := by
  obtain ⟨p,D,x,rfl,hin⟩ := ha
  obtain ⟨d,k,u,v,hr,hb,rfl⟩ := (step_iff ..).mp e
  obtain ⟨j,hc,hd,hx⟩ := rounds_sound hr rfl
  have hv := twice_rep_le hb
  simp only [mass,work,qY,qV,qW,qD,tot2,Nat.zero_add,Nat.add_zero,Nat.mul_one] at hc hd hx hv
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm] at hd
  have he : k+j ≤ p := by omega
  have hu : v*u ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := j))
    calc
      v*u*2^j = v*2^j*u := by ring
      _ ≤ 2^k * 2^j * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)
      _ = 2^(k+j) * u := by rw [pow_add]
      _ ≤ 2^p * u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
      _ ≤ x * 2^j := hx
  refine ⟨_,_,_,rfl,?_⟩
  rw [← hc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 hu

theorem step_full (p u : ℕ) (hu : 3 ≤ u) (hp : p ≤ u) :
    step (exactPool p (2^p*u)) (exactPool (2^p) u) := by
  obtain ⟨d,t,h,ht,he⟩ := rounds_full p u hu hp p (4*p*(2^p*u)) 0 (by ring)
  subst t
  rw [Nat.zero_add] at ht
  apply (step_iff ..).mpr
  refine ⟨d,p,u,2^p,h,?_,?_⟩
  · simpa only [Nat.mul_one] using twice_rep_full p 1
  · rw [ht,exactPool,Nat.mul_assoc]

def seed : Action Pool :=
  (put 1 ⊗ₐ keep ⊗ₐ keep ⊗ₐ keep ⊗ₐ keep) ;;ₐ
    (keep ⊗ₐ put 4 ⊗ₐ keep ⊗ₐ put 1 ⊗ₐ keep).star

theorem seed_write : Fixed seed :=
  (put_one.tensor (idle.tensor (idle.tensor (idle.tensor idle)))).seq
    (idle.tensor ((put_fixed 4).tensor (idle.tensor (put_one.tensor idle)))).star

theorem seed_iff (b : Pool) : seed nilPool b ↔ ∃ x, b = exactPool 1 x := by
  rcases b with ⟨p,d,s,x,t⟩
  simp only [seed,nilPool,seq,star_iff,tensor_rep,put_rep,keep_rep,Nat.one_mul,
    tensor,put,keep,exactPool,Nat.mul_one,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,c,e,f,g⟩,⟨ha,hc,he,hf,hg⟩,j,h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨j,by dsimp only at *;omega⟩
  · rintro ⟨u,h⟩
    exact ⟨(1,0,0,0,0),⟨rfl,rfl,rfl,rfl,rfl⟩,u,by dsimp only;omega⟩

def generate (n : ℕ) := seed ;;ₐ step.rep n

theorem generate_safe {n : ℕ} {a : Pool} (h : generate n nilPool a) : valid a := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨x,rfl⟩ := (seed_iff b).mp hb
  exact Action.invariant (P := valid) @step_safe (star_iff.mpr ⟨n,h⟩) ⟨_,_,_,rfl,le_rfl⟩

theorem generate_full (n c : ℕ) (hc : 3 ≤ c) (hb : tower n ≤ c) :
    generate n nilPool (exactPool (tower n) c) := by
  induction n generalizing c with
  | zero =>
    exact ⟨_,(seed_iff _).mpr ⟨c,rfl⟩,rfl⟩
  | succ n ih =>
    rw [tower_succ] at hb ⊢
    have hu := pow_two_ge (tower n)
    have h : c ≤ 2^tower n * c := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    obtain ⟨b,hs,hb'⟩ := ih (2^tower n * c) (by omega) (by omega)
    refine ⟨b,hs,(rep_add step n 1 _ _).mpr ⟨_,hb',?_⟩⟩
    exact ⟨_,step_full _ _ hc (by omega),rfl⟩

end VASS.Six
