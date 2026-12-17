import Proofs.Upper.ReturnPrices.Options

namespace VASS.Linear.Timeline

variable {I K : Type} [Fintype I] [Fintype K] {F : Account I} {h : ℕ}
    {date : K → ℕ} {c : K → I → ℝ} {x : K → ℝ}

theorem Account.Pays.charge_nonneg (hF : F.Pays h date c x) : 0 ≤ F.charge h := by
  apply Finset.sum_nonneg
  intro t ht
  have := Finset.mem_range.mp ht
  apply Finset.sum_nonneg
  intro i _
  unfold seam
  split
  · exact abs_nonneg _
  exact add_nonneg (hF.right t (by omega) i) (hF.left (t+1) (by omega) i)

end VASS.Linear.Timeline

namespace VASS.Ordinary.Raw.Terminal

open Matrix Linear.Timeline Travel.Pricing Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}
variable {H M : ℕ} {base : Fin n → Config d}
variable {Y : ℕ} {b₀ : Arc d} {u₀ w₁ : List (Arc d)}
    {ρ : Quote T (Fee d P)}

private theorem raise_cost (M H : ℕ) (B Z X : ℝ) (hh : M ≤ H) (hb : 1 ≤ B)
    (hz : 0 ≤ Z) (hx : 0 ≤ X) :
    M * (Z + X / ((4*M+1:ℕ) : ℝ)) ≤ H * Z + B / 4 * X := by
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hz) ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have ht := mul_le_mul_of_nonneg_right hb hx
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) M)
  linarith only [ht,hu,hx]

theorem high_job (hhigh : HighBound (pricedSize d P L) M) (hh : M ≤ H)
    (hg : BoundUpdates S.graph L) (hl : S.graph.length ≤ L) (T : Finset (Fin d))
    (x y : Stock d) : (S.job T x y).Positive (rateBound d P L) H := by
  intro N _ e hv
  choose g ha he using hv
  let Q := fun k => S.query (e k).time (g k)
  have hq (k) : (Q k).Ready (pricedSize d P L) :=
    query_ready hl hg (by unfold pricedSize;omega) (ha k)
  have hd : d ≤ pricedSize d P L := by unfold pricedSize;omega
  have hi : Fintype.card (↥T ⊕ Fee d P) ≤ pricedSize d P L := by
    have : T.card ≤ d := by simpa using Finset.card_le_univ T
    rw [Fintype.card_sum,Fintype.card_coe]
    unfold pricedSize
    omega
  have hn : Fintype.card (Fin d ⊕ Fin d) ≤ pricedSize d P L := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    unfold pricedSize
    omega
  obtain ⟨R,_,hr⟩ := hhigh hd hi hn Q (4*M+1) hq (by omega)
  obtain ⟨U,fi,s,hs,hu⟩ := options S T x y e g R
  refine ⟨U,fi,s,hs,?_⟩
  intro h F ρ date μ h₀ hF hf ht
  let A := fun k => S.reverseMap ρ (e k).time
  have hA (k) : Pricing.Limited (Q k).graph (A k) (pricedSize d P L) :=
    reverseMap_limited hg ρ _
  have hread : (fun k => readings (A k) (Q k).word) = ρ.reverseChange ∘ e :=
    map_eq ρ ha he
  have ht' (k) (hk : μ k ≠ 0) (r : ℕ) (_ : 1 ≤ r) (hr' : r ≤ R) (w : List (Arc d))
      (hw : (Q k).substitute r w) :
      -((pricedSize d P L : ℝ) * w.length) ≤ F.rate (date k) ⬝ᵥ readings (A k) w := by
    obtain ⟨j,hj⟩ := hu k r hr' w hw
    have ht'' := ht k hk j (by rw [hj]; rfl)
    rw [hj] at ht''
    exact price_floor (accepts_iff.mp hw.1) ht''
  have hp := hr A h F date μ hA h₀ (by rw [hread];exact hF) hf ht'
  have eh (k) : ((Q k).word.length : ℝ) = (e k).cost :=
    congrArg (fun v => v.cost) (he k)
  simp only [hread,eh] at hp
  apply hp.trans
  apply raise_cost M H _ _ _ hh (by exact_mod_cast rateBound_pos d P L)
  · exact add_nonneg (size_nonneg (hF.left 0 h₀)) hF.charge_nonneg
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hF.nonneg k) ((eh k) ▸ Nat.cast_nonneg _)

end Retain
end VASS.Ordinary.Raw.Terminal
