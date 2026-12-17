import Statements.SideFloor
import Proofs.Upper.MassRank.Theorem
import Proofs.Upper.RankEases.Basic

/-! Adding any omitted coordinate removes the one-dimensional kernel.
Use the mass estimate separately with each such extra coordinate. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L c : ℕ} {A B : ℝ} {b : Stock d}


theorem extra_rank (hs : S ⊆ T) (hr : rankOn K S + 1 = rankOn K T)
    (hb : b ∈ silentSpace K S) (hi : i ∈ T \ S) (hp : b i ≠ 0) :
    rankOn K (insert i S) = rankOn K T := by
  have hu : insert i S ⊆ T := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 hs
  have hv : S ⊆ insert i S := Finset.subset_insert _ _
  have ht : rankOn K S < rankOn K (insert i S) := by
    apply lt_of_le_of_ne (rankOn_mono K hv)
    intro he
    have hd := (rank_iff hv).mp he
    exact hp (hd b hb.1 0 K.zero_mem hb.2 i (Finset.mem_insert_self ..))
  exact le_antisymm (rankOn_mono K hu) (by omega)

theorem side_estimate (h : S ⊆ T) (hr : rankOn K S + 1 = rankOn K T)
    (hb : b ∈ silentSpace K S) (hp : ∀ i ∈ T \ S, 0 < b i)
    (hm : ∀ D ⊆ T, rankOn K D = rankOn K T → mass T x ≤ (c : ℝ) * mass D x)
    (hn : ∀ i ∈ T, 0 ≤ x i) (hf : A ≤ mass T x)
    (hl : mass S x ≤ A / (2*((c : ℝ)+1))) (hi : i ∈ T \ S) :
    A / (2*((c : ℝ)+1)) ≤ x i := by
  have hu : insert i S ⊆ T := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 h
  have he := extra_rank h hr hb hi (hp _ hi).ne'
  have ha := hf.trans ((hm _ hu he).trans (mul_le_mul_of_nonneg_right
    (show (c : ℝ) ≤ c+1 by linarith) (mass_nonneg (fun _ hj => hn _ (hu hj)))))
  rw [show mass (insert i S) x = x i + mass S x from
    Finset.sum_insert (Finset.mem_sdiff.mp hi).2] at ha
  have hv : (0 : ℝ) < 2*((c : ℝ)+1) := by positivity
  have hl' := (le_div_iff₀ hv).mp hl
  apply (div_le_iff₀ hv).mpr
  linarith only [ha,hl']

theorem side_floor : SideFloor := by
  obtain ⟨c,hc⟩ := mass_rank
  refine ⟨c,?_⟩
  intro d L H W T S x p A K B hs h hr hb hx hm hp hf hl u hu i hi
  obtain ⟨b,hb,hb'⟩ := hb
  have hn : ∀ i ∈ T, 0 ≤ (x+u.sum) i := hp _ hu
  have hy : x+u.sum ∈ K := RankEases.cut_mem hx hm hu
  exact side_estimate h hr hb hb' (fun D hd he => hc H W T D _ hs hd hy hn he)
    hn (hf _ hu) (hl _ hu) hi

end VASS.Ordinary.Raw.Terminal.Redemption
