import Proofs.Upper.PrefixSupport.Reserve

/-! Apply the two passes, supply and the exchange to the same
prefix. Only the immediate choice on R is left open. -/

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
variable {bs : List (Visit d P)} {r₀ z₁ z₂ : Stock d}
    {m₀ p₀ q₀ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {r₃ B₀ s₀ M₀ U₁ K₃ A₀ : ℝ} {Z₀ : Reservation d}

theorem prefix_support : PrefixSupport := by
  obtain ⟨e,f,hblock⟩ := face_block
  obtain ⟨g,hex⟩ := pool_exchange
  obtain ⟨c,hc⟩ := support_price e f g
  refine ⟨c,?_⟩
  intro d P n K a b j k l G A H Z T R D S x cs us es vs F E Ω m r s α β M U
    C V ys ws h hg hk hphys hcs hus hes hvs hpool hn hu hv hcomp hfull hcone hrows
    hb hf hz hp htravel hd hr hrank ht hgap hpos hfail hle hα hα' hβ hcharge hM hU
    hx hy ho hceil hpeak
  obtain ⟨h₁,h₂,h₃⟩ := hc d n P Z.width K
  have hs := hpos.le.trans hle
  have hm := (mul_nonneg (Nat.cast_nonneg _) hs).trans hM
  have hc' : Subcones Z.cone (cs++(F::us)++(E::es)) := hcone.left
  have hb' : Budget Z.cone m (moves (cs++(F::us)++(E::es))) := by
    apply hb.trans
    unfold ws
    rw [moves_append]
    exact omit_right (hcone.right.total hvs)
  obtain ⟨fs,p,t,u,hb₀,hface,hcost⟩ := hblock G A H T R D x cs (F::us) (E::es) vs Ω
    Z.cone m s α r hg hc' hb' hk hphys hd hr hcs hus hes hvs hn hp hu hv hcomp hfull
    hα hα' hpos.le hle hceil hx hy
    (fun i hi => outside_four hα (ho i hi).2.2 hU hs h₁ hM (ho i hi).1 (ho i hi).2.1 hm)
    (fun i hi => by
      obtain ⟨ts,ht,hv⟩ := hpeak i hi
      exact ⟨ts,ht,(mul_le_mul_of_nonneg_right h₂ hs).trans hv⟩)
  have he := (hes.mem List.mem_cons_self).2.2
  have hs' : ∀ v, E.letter.admits v → v ∈ V := by
    intro v hv
    obtain ⟨Y,hY,rfl⟩ := he.pool 0 (zero_raised G A _) v hv
    exact silent_site hg hY
  obtain ⟨y,hadmit,hpaid,_⟩ := hex V T R S E.letter Z x m E.moves (scaled β u) r
    hs' (hc'.right E List.mem_cons_self) hrows he.admits
    (later_budget hc' (hcs.append hus) hes hb') hf hz hr hrank ht hgap hpos hfail
    (by rw [allowance_scaled hβ]; exact hface.scale hβ)
    (fun i hi => by rw [sum_scaled,Pi.smul_apply,hb₀.zero i hi,smul_zero])
    (later_cost hb₀.account htravel hβ (by positivity) h₃ hcharge)
  refine ⟨fs,hb₀.visits,hb₀.aligned,hpool.fixed hb₀.aligned,hb₀.retained,?_,
    parallel_pool G A V T R D Z x cs us es vs fs F E p t u β y hus hes hvs hp
      hb₀ hβ hadmit hpaid⟩
  intro t ht v hv i hi
  apply leave_half (ho i hi).1 _ ht hv
  have h₄ := (mul_le_mul_of_nonneg_right h₁ hs).trans hM
  linarith only [hcost,h₄,hm]

end VASS.Ordinary.Raw.Terminal.Redemption
