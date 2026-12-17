import Proofs.Upper.SelectAxis.Basic

/-! At a maximum displacement, no equation with positive left
coefficient can use only the price and two small displacements. -/

namespace VASS.Ordinary.Raw

open Linear.Ordered
variable {d L M N B D E R F T : ℕ} {J : Journey d}
    {G w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Axis d} {C : Chart d} {a b s t : ℤ}

namespace Selection

def Excludes (J : Journey d) (π : Price d) (i k : Fin d) (F B : ℕ) :=
  ∀ j, F*(effect J.word j).natAbs ≤ distance J →
    ∀ a b s t : ℤ, 0 < a → a.natAbs ≤ B → b.natAbs ≤ B → s.natAbs ≤ B → t.natAbs ≤ B →
    ¬∀ c, SimpleCycle J.graph c →
      a * effect c k = b * effect c j + s * effect c i + t * cost π.row c

theorem excludes (hd : d ≤ L) (hj : Served L J) (hp : π.Proper J.graph)
    (hs : π.Small L) (hl : L ≤ B) (hF : 4*Chart.multiplier B < F)
    (hr : 0 < π.total J.start J.finish)
    (hf : F*π.total J.start J.finish ≤ distance J)
    (hi : Unfunded J F i) (hk : (effect J.word k).natAbs = distance J) :
    Excludes J π i k F B := by
  intro j hm a b s t ha ha' hb hs' ht he
  have hv : BoundUpdates J.graph B := fun _ hh _ => (hj.updates _ hh _).trans hl
  have h₀ := Chart.estimate (hd.trans hl) (hj.length.trans hl) hv
    (fun l => (hs.1 l).trans hl) ha' hb hs' ht he hj.run.walk
  have h₁ := Chart.combine h₀ ha hb hs' ht (Chart.cost_le hj.run hp
    ⟨fun l => (hs.1 l).trans hl,fun q => (hs.2 q).trans hl⟩)
  have h₂ := hi.motion hj.run
  rw [hk] at h₁
  exact (scale hF (Nat.zero_le _ |>.trans_lt h₂) hr hf h₂.le hm).not_ge h₁

theorem Excludes.choose (h : Excludes J π i k F B)
    (hA : A.Valid J.graph π i M) (hm : M ≤ B) (hn : M*(M*M)+M*(M*M) ≤ B)
    (hi : F*(effect J.word i).natAbs ≤ distance J)
    (hk : (effect J.word k).natAbs = distance J) :
    LargeAxis J π i F B := by
  have he : A.Support J.graph π i k := by
    by_contra hno
    apply h i hi A.scale 0 (A.stride k) (A.fee k) (by exact_mod_cast hA.pos)
      (by rw [Int.natAbs_natCast];exact hA.size.trans hm) (Nat.zero_le _)
      ((hA.stride _).trans hm) ((hA.fee _).trans hm)
    intro c hc
    rw [zero_mul,zero_add]
    exact Axis.no_support hno hc
  have hz (j) (hj : F*(effect J.word j).natAbs ≤ distance J) :
      ¬A.Support J.graph π i j := by
    intro hj'
    obtain ⟨C,hC⟩ := chart_rule _ _ _ _ _ _ hA hj'
    exact h j hj _ _ _ _ hC.pos ((hC.small _).trans hn) ((hC.small _).trans hn)
      ((hC.stride _).trans hn) ((hC.fee _).trans hn)
      (fun c hc => hC.equation (effect c) (Submodule.subset_span ⟨c,hc,rfl⟩) k)
  obtain ⟨C,hC⟩ := chart_rule _ _ _ _ _ _ hA he
  exact ⟨A,k,C,hA.mono hm,hC.mono hn,hk,he,fun j hj =>
    ⟨hz j hj,hC.vanish hA he (hz j hj)⟩⟩

end Selection
end VASS.Ordinary.Raw
