import Proofs.Simulation

/-! Division with a prescribed remainder, multiplication and restoration.
No time limit is used to prove faithfulness. Each block executes two tests,
independently of the size of the registers being transferred. -/

namespace VASS

variable {X : Type} {V : (X → ℕ) → Prop} {r : ℕ}

def transfer (p q s : ℕ) : Cost := fun a b n =>
  ∃ j, a.1 = p*j+s ∧ b = (0,a.2+q*j) ∧ n = 1

theorem sim_transfer (hr : 0 < r) (p q s : ℕ) :
    Sim V r (fun _ => transfer p q s) := by
  apply (((sim_pump p q).pure_seq (sim_popL (.const s))).seq (sim_zeroL hr)).congr
  intro x a b n
  constructor
  · rintro ⟨z,i,k,⟨⟨y,h,hy⟩,rfl⟩,⟨hz,rfl,rfl⟩,rfl⟩
    obtain ⟨j,h₁,h₂⟩ := (pump_iff _ _ _ _).mp h
    obtain ⟨h₃,h₄⟩ := hy
    change y.1 = z.1 + s at h₃
    change y.2 = z.2 at h₄
    exact ⟨j,by omega,Prod.ext hz (h₄.symm.trans h₂),rfl⟩
  · rintro ⟨j,h,rfl,rfl⟩
    refine ⟨(0,a.2+q*j),0,1,⟨⟨(s,a.2+q*j),?_,?_,rfl⟩,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    · exact (pump_iff _ _ _ _).mpr ⟨j,h.trans (Nat.add_comm _ _),rfl⟩
    · exact Nat.zero_add _ |>.symm

/-- On input (p·j+s,0) this leaves (q·j+t,0). -/
def block (p q s t : ℕ) : Cost := fun a b n =>
  ∃ j, a.1 = p*j+s ∧ b = (q*(a.2+j)+t,0) ∧ n = 2

theorem sim_block (hr : 0 < r) (p q s t : ℕ) :
    Sim V r (fun _ => block p q s t) := by
  apply (((sim_transfer hr p 1 s).seq (sim_transfer hr 1 q 0).turn).seq
    (sim_pushL (.const t))).congr
  intro w a b n
  simp only [Cost.seq,Cost.pure,transfer,pushL,Action.tensor,put,keep,block,
    Prod.fst_swap,Prod.snd_swap,Nat.one_mul,Nat.add_zero]
  constructor
  · rintro ⟨⟨m,l⟩,i,k,⟨y,u,v,⟨j,h,rfl,rfl⟩,⟨z,hz,h',rfl⟩,rfl⟩,⟨⟨h₁,h₂⟩,rfl⟩,rfl⟩
    change a.2+j = z at hz
    subst z
    have e : l = 0 ∧ m = 0 + q*(a.2+j) := Prod.mk.inj h'
    exact ⟨j,h,Prod.ext (by dsimp only at *;omega) (by dsimp only at *;omega),rfl⟩
  · rintro ⟨j,h,rfl,rfl⟩
    refine ⟨(q*(a.2+j),0),2,0,⟨(0,a.2+j),1,1,⟨j,h,rfl,rfl⟩,⟨a.2+j,rfl,?_,rfl⟩,rfl⟩,
      ⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    simp [Prod.swap]

theorem sim_union (l : List ℕ) (T : ℕ → Cost)
    (h : ∀ i, Sim V r (fun _ => T i)) :
    Sim V r (fun _ a b n => ∃ i ∈ l, T i a b n) := by
  induction l with
  | nil => simpa [Cost.fail] using (Sim.fail (V := V) (r := r))
  | cons i l ih =>
    apply ((h i).alt ih).congr
    simp [Cost.alt]

def residue (p : ℕ) : Cost := fun a b n =>
  ∃ i ∈ List.range (p-1), block p p (i+1) (i+1) a b n

theorem sim_residue (hr : 0 < r) (p : ℕ) :
    Sim V r (fun _ => residue p) :=
  sim_union _ _ fun _ => sim_block hr _ _ _ _

theorem block_inc (p a : ℕ) (b : Pair) (n : ℕ) :
    block 1 p 0 0 (a,0) b n ↔ b = (p*a,0) ∧ n = 2 := by
  simp [block]

theorem block_dec {p : ℕ} (hp : 0 < p) (a : ℕ) (b : Pair) (n : ℕ) :
    block p 1 0 0 (a,0) b n ↔ p ∣ a ∧ b = (a/p,0) ∧ n = 2 := by
  simp only [block,Nat.add_zero,Nat.zero_add,Nat.one_mul]
  constructor
  · rintro ⟨j,rfl,rfl,rfl⟩
    exact ⟨dvd_mul_right _ _,by rw [Nat.mul_div_cancel_left _ hp],rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨_,(Nat.mul_div_cancel' h).symm,rfl,rfl⟩

theorem residue_iff {p : ℕ} (hp : 0 < p) (a : ℕ) (b : Pair) (n : ℕ) :
    residue p (a,0) b n ↔ ¬p ∣ a ∧ b = (a,0) ∧ n = 2 := by
  simp only [residue,block,Nat.zero_add,List.mem_range]
  constructor
  · rintro ⟨i,hi,j,rfl,rfl,rfl⟩
    refine ⟨?_,rfl,rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : i+1 < p)]
    omega
  · rintro ⟨h,rfl,rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero] at h
    have hl := Nat.mod_lt a hp
    have he := Nat.div_add_mod a p
    refine ⟨a % p - 1,by omega,a/p,by omega,?_,rfl⟩
    exact Prod.ext (by dsimp;omega) rfl

end VASS
