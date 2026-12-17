import Proofs.Generator.Exponential
import Proofs.Doubling

/-! The argument update (14). It uses the two separate physical slots
of the readable pair. A free redistribution beforehand makes both
directions of the implementation independent of their initial split. -/

namespace VASS.Gen.Exp

open Action

variable {X : Type} {V : (X → ℕ) → Prop}

def pairPart (x : Triple) : Pair := (x.1,x.2.1)

def dup : Action Triple :=
  (take 1 ⊗ₐ put 1 ⊗ₐ keep).star ;;ₐ (put 2 ⊗ₐ take 1 ⊗ₐ keep).star

theorem dup_iff (a b : Triple) :
    dup a b ↔ twice (pairPart a) (pairPart b) ∧ a.2.2 = b.2.2 := by
  simp only [dup,twice,forward,seq,star_iff,tensor_rep,take_rep,put_rep,keep_rep,
    Nat.one_mul,tensor,keep,pairPart]
  constructor
  · rintro ⟨z,⟨i,h₁,h₂,h₃⟩,j,h₄,h₅,h₆⟩
    exact ⟨⟨(z.1,z.2.1),⟨i,h₁,h₂⟩,j,h₄,h₅⟩,h₃.trans h₆⟩
  · rintro ⟨⟨z,⟨i,h₁,h₂⟩,j,h₄,h₅⟩,h⟩
    exact ⟨(z.1,z.2,a.2.2),⟨i,h₁,h₂,rfl⟩,j,h₄,h₅,h⟩

theorem dup_write : Writes V read3 (fun _ => dup) :=
  (take_one.tensor (put_one.tensor idle)).star.seq ((put_fixed 2).tensor (take_one.tensor idle)).star

def bit (c : ℕ) : Action Triple := (keep ⊗ₐ keep ⊗ₐ take c) ;;ₐ dup

theorem bit_write (c : ℕ) : Writes V read3 (fun _ => bit c) :=
  (idle.tensor (idle.tensor (take_fixed c))).seq dup_write

theorem bit_rep (a b : Triple) (c n : ℕ) :
    (bit c).rep n a b ↔ twice.rep n (pairPart a) (pairPart b) ∧ a.2.2 = b.2.2 + c*n := by
  induction n generalizing a with
  | zero =>
    rcases a with ⟨u,v,w⟩
    rcases b with ⟨i,j,k⟩
    simp [pairPart,rep,and_assoc]
  | succ n ih =>
    rw [rep,rep,Nat.mul_succ]
    constructor
    · rintro ⟨z,⟨u,⟨h₁,h₂,h₃⟩,h₄⟩,h⟩
      obtain ⟨e,he⟩ := (dup_iff ..).mp h₄
      obtain ⟨g,hg⟩ := (ih _).mp h
      rw [show pairPart u = pairPart a from Prod.ext (Eq.symm h₁) (Eq.symm h₂)] at e
      change a.2.2 = u.2.2 + c at h₃
      exact ⟨⟨_,e,g⟩,by omega⟩
    · rintro ⟨⟨⟨i,j⟩,e,g⟩,h⟩
      exact ⟨(i,j,b.2.2+c*n),⟨(a.1,a.2.1,b.2.2+c*n),⟨rfl,rfl,by rw [← Nat.add_assoc] at h;exact h⟩,
        (dup_iff ..).mpr ⟨e,rfl⟩⟩,(ih _).mpr ⟨g,rfl⟩⟩

def expand : Action Triple :=
  (take 1 ⊗ₐ put 1 ⊗ₐ put 1).star ;;ₐ (keep ⊗ₐ put 2 ⊗ₐ keep) ;;ₐ
    (bit 1).star ;;ₐ (bit 0).rep 3 ;;ₐ (take 2 ⊗ₐ keep ⊗ₐ keep)

theorem expand_write : Writes V read3 (fun _ => expand) :=
  (take_one.tensor (put_one.tensor put_one)).star.seq
    ((idle.tensor ((put_fixed 2).tensor idle)).seq
    ((bit_write 1).star.seq (((bit_write 0).copies (.const 3)).seq
    ((take_fixed 2).tensor (idle.tensor idle)))))

theorem exp_bound (z j : ℕ) (hj : j ≤ z) :
    8 * (2^j * (z+2)) + (z-j) ≤ 8*(z+2)*2^z := by
  have hp : 2^j + (z-j) ≤ 2^z := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hj
    rw [hu,Nat.add_sub_cancel_left,pow_add]
    have h := Nat.mul_le_mul_left (2^j) (pow_two_ge u)
    rw [Nat.mul_add,Nat.mul_one] at h
    have := Nat.le_mul_of_pos_left u (Nat.pow_pos (by decide : 0 < 2) (n := j))
    omega
  have h := Nat.mul_le_mul_left (8*(z+2)) hp
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm (z+2) (2^j)] at h
  have := Nat.le_mul_of_pos_left (z-j) (by omega : 0 < 8*(z+2))
  omega

theorem expand_le {a b : Triple} (h : expand a b) : tot3 b ≤ G (tot3 a) := by
  obtain ⟨s,e,t,⟨h₁,h₂,h₃⟩,u,g,v,k,h₄,h₅,h₆⟩ := h
  obtain ⟨i,hi⟩ := star_iff.mp e
  simp only [tensor_rep,take_rep,put_rep,Nat.one_mul,tensor,take,put] at hi
  obtain ⟨j,hj⟩ := star_iff.mp g
  obtain ⟨ej,fj⟩ := (bit_rep ..).mp hj
  obtain ⟨ek,fk⟩ := (bit_rep ..).mp k
  have hz : j ≤ tot3 a := by
    simp only [tot3,Nat.one_mul,take,put,keep] at *
    omega
  have hp : tot2 (pairPart t) ≤ tot3 a + 2 := by
    simp only [tot3,pairPart,tot2,take,put,keep] at *
    omega
  have H := (twice_rep_le ek).trans (Nat.mul_le_mul_left _ ((twice_rep_le ej).trans
    (Nat.mul_le_mul_left (2^j) hp)))
  have he := exp_bound _ _ hz
  rw [← G_add] at he
  rw [show (2:ℕ)^3 = 8 by decide] at H
  generalize G (tot3 a) = m at he ⊢
  simp only [tot2,tot3,pairPart,keep,take,put,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at *
  omega

theorem expand_exact (z : ℕ) : expand (z,0,0) (G z,0,0) := by
  have hw : twice.rep (z+3) (0,z+2) (G z+2,0) := by
    rw [rep]
    refine ⟨_,twice_full _,?_⟩
    rw [G_add,show 8*(z+2)*2^z = 2^(z+2)*(2*(z+2)) by rw [pow_add];ring]
    simpa [tot2] using twice_rep_full (z+2) (2*(z+2))
  obtain ⟨b,hb,hc⟩ := (rep_add ..).mp hw
  refine ⟨(0,z,z),?_,(0,z+2,z),⟨rfl,rfl,rfl⟩,(b.1,b.2,0),?_,
    (G z + 2,0,0),?_,rfl,rfl,rfl⟩
  · rw [star_iff]
    exact ⟨z,by simp [tensor_rep,take_rep,put_rep,tensor,take,put]⟩
  · rw [star_iff]
    exact ⟨z,(bit_rep ..).mpr ⟨hb,by simp⟩⟩
  · exact (bit_rep ..).mpr ⟨hc,by simp⟩

def shuffle := backward.star ;;ₐ forward.star

theorem shuffle_iff (a b : Pair) : shuffle a b ↔ tot2 a = tot2 b := by
  simp only [shuffle,seq,backward_star,tot2]
  simp only [star_iff,forward_rep]
  constructor
  · rintro ⟨z,⟨i,hi,hi'⟩,j,hj,hj'⟩; omega
  · intro h
    exact ⟨(a.1+a.2,0),⟨a.2,rfl,by simp⟩,b.2,h,by simp⟩

def pool (x : Triple) : Pair := (x.1,tot2 x.2)
def raw (a b : Pair) : Prop := ∃ x y, pool x = a ∧ pool y = b ∧ expand x y

theorem raw_write : Writes V (pairRead one pooled) (fun _ => raw) := by
  apply ((idle.tensor (backward_write.star.seq forward_write.star)).seq
    expand_write).refine (g := pool)
  intro i
  constructor
  · rintro a b ⟨z,⟨he,h⟩,hb⟩
    exact ⟨z,b,Prod.ext (Eq.symm he) ((shuffle_iff ..).mp h).symm,rfl,hb⟩
  · rintro a b ⟨x,y,h,e,g⟩
    exact ⟨y,⟨x,⟨(congrArg Prod.fst h).symm,
      (shuffle_iff ..).mpr (congrArg Prod.snd h).symm⟩,g⟩,e⟩

theorem raw_exact (z : ℕ) : raw (z,0) (G z,0) := ⟨_,_,rfl,rfl,expand_exact z⟩

theorem raw_le {a b : Pair} (h : raw a b) : tot2 b ≤ G (tot2 a) := by
  obtain ⟨x,y,rfl,rfl,e⟩ := h
  simpa only [tot2,pool,tot3,Nat.add_assoc] using expand_le e

end VASS.Gen.Exp
