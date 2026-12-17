import Proofs.Blocks
import Proofs.Control
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.List.FinRange

/-! The source lemma. Store an arbitrary fixed tuple of registers as the
exponents of different primes. The second register is scratch. It is
always zero at an instruction boundary of the faithfully simulated run. -/

namespace VASS.Machine
noncomputable section

variable {m q : ℕ}

def prime (i : Fin m) := Nat.nth Nat.Prime i.val

theorem prime_prime (i : Fin m) : Nat.Prime (prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

theorem prime_inj : Function.Injective (prime (m := m)) :=
  fun _ _ h => Fin.ext (Nat.nth_injective Nat.infinite_setOf_prime h)

def number (a : Fin m → ℕ) := ∏ i, prime i ^ (a i)

theorem number_init (M : Machine m q) (w : Word) :
    number (M.initial w).2 = prime M.input ^ inputCode w := by
  unfold number
  rw [Finset.prod_eq_single_of_mem M.input (Finset.mem_univ _)]
  · simp [initial]
  · intro j _ hj
    simp [initial,hj]

theorem number_add (a : Fin m → ℕ) (i : Fin m) :
    number (Function.update a i (a i + 1)) = prime i * number a := by
  have he (v : Fin m → ℕ) : number v =
      (prime i ^ v i) * ∏ j ∈ Finset.univ.erase i, prime j ^ v j :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [he,he a,Function.update_self,pow_succ',mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem number_sub (a : Fin m → ℕ) (i : Fin m) (h : a i ≠ 0) :
    number a = prime i * number (Function.update a i (a i - 1)) := by
  have he := number_add (Function.update a i (a i-1)) i
  rwa [Function.update_self, Nat.sub_add_cancel (by omega : 1 ≤ a i),
    Function.update_idem,Function.update_eq_self] at he

theorem number_dvd (a : Fin m → ℕ) (i : Fin m) : prime i ∣ number a ↔ a i ≠ 0 := by
  constructor
  · intro hd hz
    obtain ⟨j,_,hj⟩ := ((prime_prime i).prime.dvd_finset_prod_iff _).mp hd
    have hij := (Nat.prime_dvd_prime_iff_eq (prime_prime i) (prime_prime j)).mp
      ((prime_prime i).dvd_of_dvd_pow hj)
    obtain rfl := prime_inj hij
    change prime i ∣ prime i ^ a i at hj
    rw [hz,pow_zero] at hj
    exact (prime_prime i).prime.not_dvd_one hj
  · exact fun h => ⟨_,number_sub a i h⟩

def dest (i j : Fin q) (e : Cost) : Cost := if i = j then e else Cost.fail

def edge (M : Machine m q) (i j : Fin q) : Cost :=
  match M.code i with
  | .inc u v => dest v j (block 1 (prime u) 0 0)
  | .branch u v z =>
    (dest v j (residue (prime u))).alt (dest z j (block (prime u) 1 0 0))
  | .halt _ => dest i j (block 1 1 0 0)

variable {X : Type} {V : (X → ℕ) → Prop} {r : ℕ}

theorem sim_dest (i j : Fin q) {e : Cost} (h : Sim V r (fun _ => e)) :
    Sim V r (fun _ => dest i j e) := by
  by_cases he : i = j
  · simpa only [dest, if_pos he] using h
  · simpa only [dest, if_neg he] using (Sim.fail (V := V) (r := r))

theorem sim_edge (hr : 0 < r) (M : Machine m q) (i j : Fin q) :
    Sim V r (fun _ => M.edge i j) := by
  unfold edge
  cases M.code i with
  | inc => exact sim_dest _ _ (sim_block hr _ _ _ _)
  | branch => exact (sim_dest _ _ (sim_residue hr _)).alt (sim_dest _ _ (sim_block hr _ _ _ _))
  | halt => exact sim_dest _ _ (sim_block hr _ _ _ _)

theorem dest_iff (i j : Fin q) (e : Cost) (a b : Pair) (n : ℕ) :
    dest i j e a b n ↔ i = j ∧ e a b n := by
  unfold dest
  split <;> simp_all [Cost.fail]

def repr (x : Config m q) := (number x.2,0)

theorem edge_iff (M : Machine m q) (x : Config m q) (j : Fin q) (b : Pair) (n : ℕ) :
    M.edge x.1 j (repr x) b n ↔ (M.next x).1 = j ∧ b = repr (M.next x) ∧ n = 2 := by
  unfold edge next repr
  cases he : M.code x.1 with
  | inc i v => simp only [dest_iff,block_inc,number_add]
  | branch i v z =>
    have hp := (prime_prime i).pos
    simp only [Cost.alt,dest_iff,residue_iff hp,block_dec hp,number_dvd]
    by_cases h : x.2 i = 0
    · simp [h]
    · have hdiv : number x.2 / prime i = number (Function.update x.2 i (x.2 i - 1)) := by
        rw [number_sub x.2 i h,Nat.mul_div_cancel_left _ hp]
      simp [h,hdiv]
  | halt => simp only [dest_iff,block_inc,Nat.one_mul]

end
end VASS.Machine
