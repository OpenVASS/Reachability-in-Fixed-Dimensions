import Proofs.Upper.FaceSections.Sections

/-! Apply partial supply on the true suffix of visits. On the
retained prefix the total variation bound still applies after any
ordinary operation preserving physical variation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}
variable {Λ : Finset (Fee d B)} {X' : ℕ} {es' : List (Visit d P)}
variable {vs us fs gs : List (Visit d P)} {k₀ e₀ K₁ K₂ E₁ E₂ E₃ : ℕ}
    {m₁ m₂ u₁ u₂ v₁ v₂ : List (Stock d)} {Ω : Finset (Letter d P)}

theorem face_block : FaceBlock := by
  obtain ⟨c,hc⟩ := face_sections
  obtain ⟨c',hc'⟩ := large_payment
  refine ⟨c,c',?_⟩
  intro d P B n a b j k l K G A H T R D x cs us es vs Ω J p₀ s α r E U F L h
    hG hI hB hk hf hd hr hcs hus hes hvs hn hp hu hu' hds he hα hα' hpos hr'
    hlow hx hy ho hj
  have hn₀ : (cs++us++es).length ≤ n := (List.prefix_append _ vs).length_le.trans hn
  have hn₁ : vs.length ≤ n := by
    rw [List.length_append] at hn
    exact (Nat.le_add_left ..).trans hn
  rw [moves_append (cs++us++es)] at hp
  obtain ⟨fs,f,g,p,q,u,hsec,hface⟩ := hc G A H R D x cs us es J p₀ s r hG hI hB hk hf hd
    hcs hus hes hn₀ (hp.first.sub hr) hpos hr' hlow hx hy
  have hl : ((requestCost d K n + F:ℕ):ℝ)*s ≤ L*s := by
    unfold L
    rw [add_mul]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hpos.trans hr'))
  have hfree : FreeOrder (T \ R) x (moves fs) := by
    apply hsec.free_order
    intro i hi
    have hh : 0 ≤ h i := hp.last.start (Finset.mem_sdiff.mp hi).1
    exact hl.trans ((le_add_of_nonneg_right (mul_nonneg hα hh)).trans (ho _ hi).1)
  obtain ⟨_,ha⟩ := hc' d n (columnBound d P)
  obtain ⟨w,t,m₁,m₂,hadv,hm,hadj⟩ := ha Visit.letter Ω Letter.generates T R D (cs++us)
    us es vs x h u.sum (moves fs) f g p q (pooled vs) α s
    ((requestCost d K n + F:ℕ):ℝ) F hd hr hu he hsec.supply hsec.payment hsec.early hsec.late
    hsec.paid hsec.signs hsec.balance (Retain.letter_columns d P) hn₁ hu' hds hvs.coarsens.2
    (paid_coarsen hvs.coarsens.1 hp.last) hα hα' hy hsec.allowance hsec.small
    hsec.zero (fun i _ => congrFun hsec.entrance i) ho
    (fun i hi => suffix_peak (hj i hi))
  exact ⟨_,_,_,_,hsec.block hvs hfree hadv.late hm hadj,hface,
    (Plain.first_travel (Plain.first_travel hsec.allowance)).trans hl⟩

end VASS.Ordinary.Raw.Terminal.Redemption
