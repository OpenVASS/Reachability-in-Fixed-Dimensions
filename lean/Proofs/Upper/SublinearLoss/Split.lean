import Proofs.Upper.SublinearLoss.Middle

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem split (ih : Claim d I J K O m n) (h : Scale n m R T q x)
    (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1+1) A)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hc : G.calm s U X.rate T)
    (hp : P ⊆ G.roots s U) (hu : P.Nonempty) (hi : index X G s U P A.width < n+1)
    (hr : r.inside s) (hg : r.good) (hb : G.calm r P X.rate (q^3*x)) :
    -X.cost r ≤ 4*q*x * X.bill G s U A.precision +
      3*(T/R^2)*X.interior G r U A.precision := by
  have hf := hx.bill_nonneg A.precision
  have hq := h.qpos
  have ht := h.tpos
  have hd := h.xpos
  have hj := (hx.sub hr hg).interior_nonneg A.precision
  have h₀ := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hd.le h.qone) hf
  let Z := r.times.filter fun t => Close X G s U P t (m*x)
  by_cases hZ : Z.Nonempty
  · obtain ⟨t,ht,hmin⟩ := Z.exists_min_image id hZ
    obtain ⟨ht,hsmall⟩ := mem_filter.mp ht
    obtain ⟨hl,hu'⟩ := mem_times.mp ht
    let v : Span := ⟨t,r.hi⟩
    let u : Span := ⟨r.lo,t⟩
    have hv : v.inside r := ⟨hl,le_rfl⟩
    have h₁ := middle ih h hrd hx hn hc hp hu hi hr hg hv hu'
      (hb.sub hv Subset.rfl) hsmall
    have h₂ : -X.cost u ≤ x * X.bill G s U A.precision := by
      rcases hl.eq_or_lt with he|he
      · have he' : u.times = ∅ := Ico_eq_empty_of_le he.ge
        simpa [Track.cost,total,he'] using (mul_nonneg hd.le hf)
      have hu'' : u.inside r := ⟨le_rfl,hu'.le⟩
      refine high ih h hrd hx hc hp hu hi (hu''.trans hr) he ?_
      intro j hj he'
      exact (mem_times.mp hj).2.not_ge (hmin j (mem_filter.mpr ⟨hu''.times hj,he'⟩))
    have he : X.cost u + X.cost v = X.cost r := total_split _ hl hu'.le
    linarith only [he,h₀,h₁,h₂]
  have he (t) (ht : t ∈ r.times) : ¬Close X G s U P t (m*x) :=
    fun h => hZ ⟨t,mem_filter.mpr ⟨ht,h⟩⟩
  have h₁ := high ih h hrd hx hc hp hu hi hr hg he
  have h₂ : 0 ≤ 3*(T/R^2)*X.interior G r U A.precision := by positivity
  linarith only [h₀,h₁,h₂,mul_nonneg hd.le hf]

end Loss

end VASS.Ordinary.Travel.Pricing
