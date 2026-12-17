import Proofs.Upper.FreshSigns.Rank

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L s h U M B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F : Journey d} {H K : Space d} {J V W : Finset (Fin d)} {i : Fin d}
  {A : Middle d} {C : Chunk d} {t : List (Chunk d)}

theorem positive_line {a : Stock d} (ha : a ∈ K) (hp : Available J a)
    (hr : rankOn K J = 1) : PositiveLine K J := by
  have hn : J.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,rank_empty] at hr
    contradiction
  obtain ⟨j,hj⟩ := hn
  have hpos := hp.2 j hj
  let u : K.map (mask J) := ⟨_,a,ha,rfl⟩
  have hu : u ≠ 0 := by
    intro he
    have hm : mask J a = 0 := congrArg Subtype.val he
    exact hpos.ne' (mask_zero.mp hm _ hj)
  refine ⟨j,hj,fun i => a i / a j,div_self hpos.ne',
    fun i hi => div_pos (hp.2 i hi) hpos,?_⟩
  intro v hv i hi
  let z : K.map (mask J) := ⟨_,v,hv,rfl⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hr z
  have ht : c • mask J a = mask J v := congrArg Subtype.val hc
  have he (k : Fin d) (hk : k ∈ J) : c * a k = v k := by
    simpa [mask_apply,hk] using congrFun ht k
  rw [← he i hi,← he j hj,mul_assoc,mul_div_cancel₀ _ hpos.ne']

theorem projection_ranks : ProjectionRanks := by
  refine ⟨fun H => rank_sum H,?_,?_⟩
  · intro d H J W hj K
    have hs := silent_support hj W
    exact ⟨rank_supported hs,fun _ hx _ hy => supported_inj hs hx hy⟩
  · intro d H J B t ht C hc D hd K
    obtain ⟨a,_,ha,hp⟩ := ht.signs C hc
    have hv : Available D (liftMark a) := ⟨hp.1,fun i hi => hp.2 i (hd hi)⟩
    exact ⟨⟨_,ha,hv⟩,positive_line ha hv⟩

end VASS.Ordinary.Raw.Terminal
