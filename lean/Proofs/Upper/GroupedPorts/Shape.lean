import Proofs.Upper.GroupedPorts.Read

namespace VASS.Ordinary.Raw.Grouping

open Chain Linear
variable {d p q r k b L M N B R P Q D : ℕ}
    {x y z X Y Z : Config d} {i j l : Fin d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {A : Model d}

open scoped Classical

theorem fits (hh : Fits M A.row) (hw : ∀ i, f.weight i ≤ M) (hm : 0 < M) :
    Fits M (row A f) := by
  have he (i j : Fin d) : (Logarithmic.times (f.weight i) i j).natAbs ≤ M := by
    unfold Logarithmic.times one
    split <;> simp [hw i]
  rintro (j|j|j) (a|i|i|i) <;>
    simp only [row,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg,Pi.zero_apply] <;>
    first | exact hh _ _ | exact he _ _ | exact one_fits _ _ hm | exact Nat.zero_le _

theorem local_wrap (hf : f.Small M)
    (hx : f.Ties s J.start K.start) (hy : f.Ties s J.finish K.finish)
    (h : A.Local K.start.stock K.finish.stock P R) (hp : P+(M+d) ≤ Q) :
    (wrap A J f s).Local J.start.stock J.finish.stock Q R := by
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩
  · change Fintype.card (Vars A) ≤ _
    simp only [Vars,Fintype.card_sum,Fintype.card_fin]
    have := h.cols
    omega
  · change Fintype.card (Rows A) + d ≤ _
    simp only [Rows,Fintype.card_sum,Fintype.card_fin]
    have := h.rows
    omega
  · exact fits (fun _ _ => (h.coeff _ _).trans (Gap.exp_mono (by omega)))
      (fun i => (hf.1 i).trans ((show M ≤ Q by omega).trans (Gap.exp Q))) (Nat.pow_pos (by decide))
  · change SmallReadings _ (row A f) (wrap A J f s).old
    have ht : M ≤ 2^(R+Q) := le_trans (by omega) (Gap.exp _)
    rintro (j|i|i)
    · rw [usual]
      exact (h.rhs j).trans (Gap.exp_mono (by omega))
    · rw [first_old hx h.start,Int.natAbs_natCast]
      exact (hf.2 _ _).trans ht
    · rw [last_old hy h.finish,Int.natAbs_natCast]
      exact (hf.2 _ _).trans ht

end VASS.Ordinary.Raw.Grouping

namespace VASS.Ordinary.Raw

open Chain Grouping Bounds

theorem grouped_ports : GroupedPorts := by
  rintro d J K D M ⟨f,s,hf,hm,hg,_,hx,hy⟩ ⟨g,h₀,he⟩
  refine ⟨g,by omega,?_⟩
  intro B R hb hd hr hv
  have hp : B^D + (M+d) ≤ B^(D+M+d+2) := Gap.add_power hb (by omega) (by omega)
  obtain ⟨A,hA⟩ := he B R hb (by omega) (by omega) hv
  exact ⟨wrap A J f s,local_wrap hm hx hy hA.1 hp,
    fun v hs hn => restore hf hg hx hy hA hs hn⟩

theorem grouping_rule : GroupingRule := by
  intro k
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := group_minima
    have h := elementary_start (id : ℕ → ℕ)
    have hm := h.elementary b
    obtain ⟨c,hc⟩ := (((hm.elementary a).add hm).add h).add (.const 2)
    refine ⟨c,?_⟩
    intro d J L hL hd h hk
    obtain ⟨K,hK,_,he,hs,hg⟩ := hb _ _ hd h
    have h₀ : L ≤ elementary b L := (Nat.le_add_right ..).trans (elementary_ge ..)
    have h₁ := ha K _ (hL.trans_le h₀) (hd.trans h₀) hK (he.trans hk) hs
    have h₂ : elementary a (elementary b L)+elementary b L+L+2 ≤ elementary c L := hc L
    exact (grouped_ports _ _ _ _ hg h₁).enlarge (by omega)
  · rintro ⟨a,ha⟩
    exact ⟨a,fun J L hL hd h hk _ => ha J L hL hd h hk⟩

end VASS.Ordinary.Raw
