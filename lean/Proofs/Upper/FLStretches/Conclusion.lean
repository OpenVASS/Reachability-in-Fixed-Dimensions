import Statements.ForcedLows
import Proofs.Upper.Conic.Basic
import Proofs.Upper.FLStretches.Trim
import Proofs.Upper.FLScaling.Stretches
import Proofs.Upper.FLOffsets.Theorem

/-! FL Theorem 1 from the estimate on the peaks between failed requests.
Only interior requests are passed to the price argument. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain

variable {d n P m A K M : ℕ} {S : Positions d n P} {T R : Finset (Fin d)}
    {x : Stock d} {s : ℝ} {offset : Fin d → ℝ} {a b : Fin m → ℕ}

def FailedPeakBound (S : Positions d n P) (T R : Finset (Fin d)) (x : Stock d)
    (s : ℝ) (offset : Fin d → ℝ) (A K M : ℕ) : Prop :=
  ∀ first last : Fin (stretchBound d A K d + 1) → ℕ,
    OrderedIntervals first last → (∀ i, 0 < first i ∧ last i < n) →
    (∀ i f, Alternative S T x f →
      ¬ ∀ t, first i ≤ t → t ≤ last i → s / M ≤ reading R x f t) →
    ∀ W : Stretches d, W.tests = T → W.basis = R → W.count = stretchBound d A K d →
      W.stock = (fun t => x + ((List.ofFn S.old).take t).sum) → W.scale = s →
      W.cuts W.count < n → Geometry W A offset → PeakSeparation W first last →
      PeakEstimate W n K

theorem old_is_alternative (hv : S.Valid) (hp : Paid T x (List.ofFn S.old)) :
    Alternative S T x S.old := by
  refine ⟨hv.source,?_,hp,fun _ _ => rfl⟩
  unfold Budget
  rw [sub_self]
  have hz : variation (0 : Stock d) = 0 := by funext i; simp [variation]
  exact ⟨Conic.zero _,by simp [Preserves,expense,hz]⟩

theorem forced_lows_of_peaks (hA : 2 ≤ A) (hM : stretchBound d A K d + 3 ≤ M)
    (hv : S.Valid) (hR : R ⊆ T) (hp : Paid T x (List.ofFn S.old)) (hs : 0 < s)
    (haffine : ∀ k j, j ∈ T \ R →
      |(x + ((List.ofFn S.old).take k).sum) j - offset j| ≤ (A:ℝ)*reading R x S.old k)
    (hab : ∀ i, a i ≤ b i ∧ b i ≤ n)
    (hsep : ∀ i j, i < j → ∃ t, b i < t ∧ t < a j ∧ s ≤ reading R x S.old t)
    (hm : M < m) (hpeak : FailedPeakBound S T R x s offset A K M) :
    ∃ i f, Alternative S T x f ∧ ∀ t, a i ≤ t → t ≤ b i → s ≤ M * reading R x f t := by
  by_contra hnone
  let N := stretchBound d A K d
  have hlen : N + 3 ≤ m := hM.trans hm.le
  let first (i : Fin (N+1)) := a (internalIndex hlen i)
  let last (i : Fin (N+1)) := b (internalIndex hlen i)
  have ord : OrderedIntervals a b := by
    refine ⟨fun i => (hab i).1,?_⟩
    intro i j hij
    obtain ⟨_,hl,hr,_⟩ := hsep i j hij
    exact hl.trans hr
  obtain ⟨order,inner⟩ := trim_intervals hlen ord (fun i => (hab i).2)
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hpos : (0:ℝ) < M := zero_lt_one.trans_le h1
  have failure (i : Fin (N+1)) (f : Fin n → Stock d) (hf : Alternative S T x f) :
      ¬ ∀ t, first i ≤ t → t ≤ last i → s / M ≤ reading R x f t := by
    intro h
    apply hnone
    refine ⟨internalIndex hlen i,f,hf,?_⟩
    intro t hl hr
    exact (div_le_iff₀' hpos).mp (h t hl hr)
  let stock (t : ℕ) := x + ((List.ofFn S.old).take t).sum
  have low (i : Fin (N+1)) : ∃ t, first i ≤ t ∧ t ≤ last i ∧ mass R (stock t) < s := by
    by_contra h
    apply failure i S.old (old_is_alternative hv hp)
    intro t hl hr
    exact (div_le_self hs.le h1).trans
      (le_of_not_gt (fun ht => h ⟨t,hl,hr,ht⟩))
  have high (i : Fin N) : ∃ t, last i.castSucc ≤ t ∧ t ≤ first i.succ ∧
      s ≤ mass R (stock t) := by
    have hij : internalIndex hlen i.castSucc < internalIndex hlen i.succ := by
      change i.val+1 < i.val+1+1
      exact Nat.lt_succ_self _
    obtain ⟨t,hl,hr,ht⟩ := hsep _ _ hij
    exact ⟨t,hl.le,hr.le,ht⟩
  obtain ⟨W,ht,hr,hcount,hstock,hscale,g,cuts,sep⟩ :=
    stretches_from_intervals first last order T R stock offset s hR hs
      (fun k j hj => hp _ (List.take_prefix k _) j hj) haffine low high
  have hend : W.cuts W.count < n := by
    rw [hcount]
    exact (cuts (Fin.last N)).2.trans_lt (inner (Fin.last N)).2
  have est := hpeak first last order inner failure W ht hr hcount hstock hscale hend g sep
  have bound := offsets_bound_dim g (est.string g hend.le) hA
  rw [hcount] at bound
  exact Nat.not_succ_le_self N bound

end VASS.Ordinary.Raw.Terminal.Redemption.FL
