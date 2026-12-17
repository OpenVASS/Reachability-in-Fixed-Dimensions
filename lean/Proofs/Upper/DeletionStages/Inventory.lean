import Statements.DeletionStages
import Proofs.Upper.DeletionPotential.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}

variable [Fintype K]

theorem same_size (h : ∀ a, (words y a).Perm (words e a)) : size y = size e :=
  Finset.sum_congr rfl fun a _ => (h a).length_eq

theorem same_gain [Fintype I] (t : K → Term d I J) (m : K → ℕ)
    (h : ∀ a, (words y a).Perm (words e a)) : gain t m y = gain t m e := by
  apply Finset.sum_congr rfl
  intro a _
  rw [Term.gain,Term.gain,value,value,readings_perm _ (h a)]

theorem same_target [Fintype O] (A : K → O → Arc d → ℤ)
    (h : ∀ a, (words y a).Perm (words e a)) : target A y = target A e := by
  have he : observe A (words y) = observe A (words e) := by
    funext i
    exact Finset.sum_congr rfl fun a _ => reading_perm _ (h a)
  rw [target,target,he]

theorem same_local [Fintype P] (U : K → P → Arc d → ℤ)
    (h : ∀ a, (words y a).Perm (words e a)) :
    localSize U (words y) = localSize U (words e) := by
  apply Finset.sum_congr rfl
  intro a _
  simp only [reading_perm _ (h a)]

theorem stage_le (e : K → Holding d) : stage e ≤ Fintype.card K := Nat.sub_le ..

theorem stage_lt (h : ¬ (e a).high (Q a) H) : stage e < Fintype.card K := by
  have hp : 1 ≤ (e a).active := by
    cases he : e a with
    | walk => exact le_rfl
    | pile => rw [he] at h;exact (h trivial).elim
  have hn : 1 ≤ activeCount e := hp.trans (Finset.single_le_sum
    (f := fun a => (e a).active) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  unfold stage
  have := active_le e
  omega

theorem active_update [DecidableEq K] (h : u.active < (e a).active) :
    activeCount e = activeCount (Function.update e a u) + 1 := by
  have he (i : K) : (e i).active =
      (Function.update e a u i).active + if i = a then 1 else 0 := by
    by_cases hi : i = a
    · subst i
      simp only [Function.update_self,if_true]
      have hb : (e a).active ≤ 1 := by cases e a <;> simp [Holding.active]
      omega
    · simp [hi]
  rw [activeCount,activeCount]
  conv_lhs => arg 2; ext i; rw [he i]
  simp [Finset.sum_add_distrib]

end VASS.Ordinary.Travel.Pricing.Shorten
