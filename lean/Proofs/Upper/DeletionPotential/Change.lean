import Proofs.Upper.DeletionPotential.Size

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}

variable [Fintype K]

theorem observe_split (A : K → O → Arc d → ℤ) (h : ∀ a, (f a ++ g a).Perm (w a)) :
    observe A w = observe A f + observe A g := by
  funext i
  rw [Pi.add_apply,observe,observe,observe,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [← reading_perm _ (h a),reading_append]

theorem target_split [Fintype O] (A : K → O → Arc d → ℤ)
    (h : ∀ a, (words y a ++ f a).Perm (words e a)) :
    target A y ≤ target A e + normI (observe A f) := by
  have he := eq_sub_of_add_eq (observe_split A h).symm
  rw [target,he]
  exact normI_sub _ _

theorem local_split [Fintype P] (U : K → P → Arc d → ℤ) (h : ∀ a, (f a ++ g a).Perm (w a)) :
    localSize U w ≤ localSize U f + localSize U g := by
  rw [localSize,localSize,localSize,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [← reading_perm _ (h a),reading_append]
  exact normI_add (fun i => reading (U a i) (f a)) (fun i => reading (U a i) (g a))

theorem gain_split [Fintype I] (t : K → Term d I J) (m : K → ℕ)
    (h : ∀ a, (words y a ++ f a).Perm (words e a)) :
    gain t m e = gain t m y + ∑ a, pairing t f a := by
  rw [gain,gain,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Term.gain,Term.gain,value,value,← readings_perm _ (h a),
    readings_append,dotProduct_add,pairing]
  exact add_right_comm ..

theorem sum_credit [Fintype I] (t : K → Term d I J) (m : K → ℕ)
    (b : ℝ) (e : K → Holding d) :
    (∑ a, (t a).credit b (m a) (words e a)) = gain t m e + b * size e := by
  simp only [Term.credit,reserve,Term.gain,gain,size,lengthSum,Nat.cast_sum,Finset.mul_sum,
    Finset.sum_add_distrib]

end VASS.Ordinary.Travel.Pricing.Shorten
