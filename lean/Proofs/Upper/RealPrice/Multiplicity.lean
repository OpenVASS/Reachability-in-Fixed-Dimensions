import Proofs.Upper.RealPrice.Zero

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}
variable {x : K → ℝ}

namespace Rays

theorem rayCount_pos (n o L M : ℕ) : 1 ≤ rayCount n o L M :=
  Nat.pow_pos (Nat.succ_pos _)

variable [Fintype K]

theorem initial_bound (hs : ∀ a, (t a).query.Small M) (hm : Linear.Bounded B m) :
    size (beginAt t m L M) ≤ Fintype.card K * (B*M) := by
  have he (a : K) : (words (beginAt t m L M) a).length ≤ B*M := by
    rw [words,beginAt,Holding.inventory,copies_length]
    exact Nat.mul_le_mul (hm a) (hs a).1
  simpa [size,lengthSum] using Finset.sum_le_sum (s:=Finset.univ) fun a _ => he a

theorem peak_eq (t : K → Term d I J) (m : K → ℕ) (L M : ℕ) :
    peaks (beginAt t m L M) = 1 + Fintype.card K * (1 + (M+M*L)) := by
  simp [peaks,peakCharge,beginAt,Holding.peak]

theorem enough {o : ℕ} (hs : ∀ a, (t a).query.Small M)
    (hm : Linear.Bounded (rayCount (Fintype.card K) o L M) m) (a : K) :
    repeatBound C E (beginAt t m L M) * positive m a ≤ rayLimit (Fintype.card K) o L M C E := by
  have hn := initial_bound (L:=L) hs hm
  rw [repeatBound,peak_eq,rayLimit]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (max_le (rayCount_pos ..) (hm a))
  unfold multiplier
  gcongr

variable [Fintype I] [Fintype J] [Fintype O] [Fintype P]

theorem nonnegative (h : Rules S t A U b θ E M D R) (hb : b ≤ θ)
    (hd : rayLimit (Fintype.card K) (Fintype.card O) S.input M S.coeff E ≤ D)
    (hm : Linear.Bounded (rayCount (Fintype.card K) (Fintype.card O) S.input M) m) :
    let e := beginAt t m S.input M
    E * θ * localSize U (words e) ≤ 2 * (E * gain t m e +
      θ * priceWeight S.coeff * ((E:ℝ) * target A e + size e)) := by
  have hi := integral_price S (issue m t) A U b θ E M D R (positive m)
  dsimp only at hi
  rw [initial_eq,gain_eq] at hi
  exact hi (rules h m) hb (fun _ => le_max_left ..)
    (fun a => (enough h.small hm a).trans hd)

end Rays

end VASS.Ordinary.Travel.Pricing.Shorten
