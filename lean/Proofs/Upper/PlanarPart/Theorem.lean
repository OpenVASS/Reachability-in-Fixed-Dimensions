import Proofs.Upper.PlanarPart.Pick

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n L E X T M U B l p r b c N K s h : ℕ} {G w u v : List (Arc d)}
    {W F D : Finset (Fin d)} {x y z : Config d} {A : Chunk d}
    {H : Space d} {t us vs : List (Site d)} {Y : Site d} {i : Fin d}
    {m : Fin n → Stock d} {a : Fin n → ℝ} {α : Stock d}

namespace StockPath

variable {m' : Fin A.word.length → Stock d} {a' : Fin A.word.length → ℝ}

theorem Recorded.plan (ht : Recorded G A M T m' a' 0 A.word.length N)
    (hs : StackStock G H A m' E)
    (ha : Feasible D (fun i => (A.start.stock i : ℝ) + E) m' a') (hn : N ≤ M) :
    ∃ t, PeakPlan G D A M T E t := by
  obtain ⟨t,hd,hc,he,hp⟩ := ht
  have hz : pos m' a' 0 = 0 := before_zero _
  refine ⟨_,hd,hc.le.trans hn,?_,?_⟩
  · intro i hi u v e
    obtain ⟨q,hq⟩ := hp _ _ e
    rw [hq,chord,hz,sub_zero]
    have h₀ := ha.paid i hi q
    change 0 ≤ (A.start.stock i : ℝ) + E + pos m' a' q i at h₀
    linarith
  · intro i
    rw [he,chord,hz,sub_zero,pos_full _ _ le_rfl,ha.endpt]
    exact hs.total _

end StockPath

theorem planar_part : PlanarPart := by
  obtain ⟨a,ha⟩ := StockPath.budget
  obtain ⟨b,hb⟩ := stack_budget
  refine ⟨a,b,?_⟩
  intro d G H A D L s h U R p q z hd hl hv hg hc hh hr hw
  obtain ⟨cs,ht⟩ := projected_stack _ _ _ _ _ _ _ _ hc.run hl hv hc.ceiling
  have hs := ht.stock (hb d L U hd) hg hc.run
  have hp := hs.paid D (fun i => (A.start.stock i : ℝ)) (fun _ _ => le_rfl)
  have hτ := StockPath.visits ht hc.run hl hv (fun X => (ha d L X hd).1)
  obtain ⟨x,y,hxy,f,N,hf,hn,hN⟩ := StockPath.contact_bands _ _ _ _ _ _ _ R _ p q z
    hh hs.silent hp hτ hr hw
  exact ⟨x,y,hxy,(hn.record (Nat.zero_le _) le_rfl hf.positive).plan hs hf
    (hN.trans (ha d L (R x) hd).2)⟩

end VASS.Ordinary.Raw.Terminal
