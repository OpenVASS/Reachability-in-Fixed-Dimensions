import Proofs.Upper.PendingChoice.Choice

/-! A failed test stores the nominal fraction. The granted
credit can only decrease in this call. Unused credit is
available on return, with all future sponsors unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)

theorem portion_ready (hz : Z.Ready G A V T x a b p L)
    (hN : N ≤ L) (hn : 1 ≤ n) (hn' : n ≤ N+1) :
    (Z.part (units N n)).Ready G A V T x a b p ((L+1)*(L+1)) := by
  apply hz.portion (Finset.Subset.refl T) rfl le_rfl le_rfl (by simp)
    (budget_iff.mpr le_rfl) _ (units_le hn') (units_bound hn)
    ((Nat.mul_le_mul_left _ (Nat.succ_le_succ hN)).trans (Nat.le_succ _))
  unfold Reservation.units
  positivity

theorem release_scale (hp : (Z.adjusted σ).Plan G A V T x a b p c j k L h)
    (hz : Z.Funded T) (hσ : σ ≤ 1) : Z.Plan G A V T x a b p c j k L h := by
  apply NestedWindows.map hp
  rintro _ _ _ _ ⟨t,ht,hn,⟨f,g,u,v,h,h₁,h₂,h₃⟩,hp⟩
  refine ⟨_,ht,hn,⟨f,g,u,v,h,h₁,h₂,h₃.trans ?_⟩,hp⟩
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hz.credit hσ) hz.limit

theorem pending_failure : PendingFailure := by
  intro d P a b c e r L N n G A H Z T bs δ σ x m μ R V U
    hr ih sc hs hd hN hn hn' hδ hσ hσ' hb hf ho hp hz hR hμ hcost
  have hpart := portion_ready hz hN hn hn'
  have hz' : ((Z.part (units N n)).adjusted σ).Ready G A V T (σ • x) a b (scaled σ m) U := by
    apply hz.subdivide (Finset.Subset.refl T) rfl le_rfl le_rfl _
      (budget_iff.mpr le_rfl) hσ hσ' _ (units_le hn') (units_bound hn)
      ((Nat.mul_le_mul_left _ (Nat.succ_le_succ hN)).trans (Nat.le_succ _))
    · exact ⟨0,V.zero_mem,by simp⟩
    unfold Reservation.units
    positivity
  apply PendingChoice.fixed
  intro i l
  rw [one_mul]
  have h₁ := Reservation.failed_plan (h := R l) hr ih.2 (scene_mono sc (Reservation.square_le L))
    (hs.mono (Reservation.square_le L)) hd hb hf (scaled_offers ho hσ.le)
    (hp.scale hσ.le) hz' ((hcost _).trans (hμ (hR (Nat.zero_le i))))
  exact (PendingPlan.reserved (release_scale h₁ hpart.funded hσ') bs hδ).sub
    le_rfl (Nat.le_succ _)

theorem pending_single (hr : 3 ≤ r) (ih : Joint e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hN : N ≤ L) (hn : 1 ≤ n) (hn' : n ≤ N+1) (hδ : 0 ≤ δ) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hf : F.Valid G A) (hp : Ledger.Paid T x F.moves)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x F.first F.last F.moves L)
    (ht : Reservation.Test d L P e μ) (hR : Monotone R₀) :
    PendingChoice G A (Z.part (units N n)) (silentSpace H A.waiting) T funds δ (σ • x)
      F.first (F.last+1) (scaled σ F.moves) c (r-1) μ R₀ 1 1 := by
  apply pending_trial (k := 0) (t := F.last) _ _ _ _ _ _ _ _ _ _ _ hR
  · intro R _ hit
    apply PendingChoice.fixed
    intro i l
    let E : Visit d P := { F with moves := scaled σ F.moves }
    have he : E.Valid G A := ⟨hf.order,hf.end_le,scaled_offers hf.source hσ.le,
      hf.include_moves,hf.pool⟩
    have hv : Visits G A F.first (F.last+1) [E] := .cons he (.nil _)
    have hp' : Ledger.Paid T (σ • x) (moves [E]) := by simpa [E] using hp.scale hσ.le
    have hc := Alphabet.Cover.pooled hv (hit l) hv.coarsens.2
      (paid_coarsen hv.coarsens.1 hp') (ht.cap (R i)) (ht.positive _) hv.coarsens.1.preserves
    have h := hc F.first F.last le_rfl le_rfl hf.order
    simp only [moves_cons,moves_nil,List.append_nil,List.length_singleton,one_mul] at h
    rw [one_mul]
    have h₁ := RankSelection.Plan.single (c := c) (j := r-1) h (by omega) (ht.positive (R i))
    exact (PendingPlan.ordinary h₁ (hz.funded.part (units_nonneg N n)) funds hδ).sub
      le_rfl (Nat.le_succ _)
  intro R hR hf'
  exact pending_failure _ _ _ _ _ _ _ _ _ _ _ _ hr ih sc hs hd hN hn hn' hδ hσ hσ'
    hf.end_le hf' hf.source hp hz hR ht.increasing ht.failed

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
