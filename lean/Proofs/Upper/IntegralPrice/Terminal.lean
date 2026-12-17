import Statements.IntegralPrice
import Proofs.Upper.DeletionRun.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten.Terminal

variable {b θ C E n N T L X U G P : ℝ}

/-- Eliminate the final target norm X using the weight (C+1)C.
Here N is the initial length and L the final length. -/
theorem stop (hc : 0 ≤ C) (he : 0 ≤ E) (hb : b ≤ θ) (ht : 0 ≤ θ) (hl : 0 ≤ L)
    (hs : E * L ≤ E * C * X + n * N) (hd : U ≤ C * L)
    (hr : -(n*T) ≤ E * (G + b * L)) :
    -(n * (T + θ * (C+1) * N)) ≤ E * (G + θ * ((C+1)*C*X - U)) := by
  have hd' := mul_le_mul_of_nonneg_left hd (mul_nonneg he ht)
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg ht (add_nonneg hc zero_le_one))
  have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg he hl)
  linarith only [hr,hd',hs',hb']

theorem cancel (he : 0 ≤ E) (hn : 0 < n)
    (h : -(n * (T + θ * (C+1) * N)) ≤ E * G) (hp : G ≤ n * P) :
    0 ≤ E*P + T + θ*(C+1)*N := by
  apply nonneg_of_mul_nonneg_left _ hn
  linarith only [h,mul_le_mul_of_nonneg_left hp he]

theorem original (hc : 0 ≤ C) (he : 1 ≤ E) (hb : b ≤ θ) (ht : 0 ≤ θ)
    (hn : 0 ≤ N) (hx : 0 ≤ X) (hu : 0 ≤ U)
    (h : 0 ≤ E*(G + θ*((C+1)*C*X-U)) + (max G 0 + b*N) + θ*(C+1)*N) :
    E*θ*U ≤ 2 * (E*G + θ*((C+1)*C+C+2) * (E*X+N)) := by
  have he' : 0 ≤ E := zero_le_one.trans he
  have hz : E*θ*U ≤ E*G + max G 0 + θ*((C+1)*C+C+2)*(E*X+N) := by
    linarith only [h,mul_le_mul_of_nonneg_right hb hn,
      show 0 ≤ θ*(C+2)*E*X by positivity,show 0 ≤ θ*(C+1)*C*N by positivity]
  rcases le_total G 0 with hg|hg
  · rw [max_eq_right hg] at hz
    linarith only [hz,show 0 ≤ E*θ*U by positivity]
  · rw [max_eq_left hg] at hz
    have h' := mul_le_mul_of_nonneg_right he hg
    linarith only [hz,h',show 0 ≤ θ*((C+1)*C+C+2)*(E*X+N) by positivity]

end VASS.Ordinary.Travel.Pricing.Shorten.Terminal
