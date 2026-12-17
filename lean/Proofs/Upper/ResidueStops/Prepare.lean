import Proofs.Upper.LicensedStops.Access

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

variable {I : Type} {R : I → Site d} {C : CheckList d} {H N X : ℕ} {α : Stock d}
  {Z : MovementPlan d} {cs : List (Chunk d)} {m : List (MovementPlan d)}
  {l : List (Slice d)} {P : Slice d}

namespace CheckList.Released

theorem bill (hc : C.Released G A w t D S H) (ht : Licensed G A L h t)
    (hj : j ∈ marks C.script) (i : Fin d) (hi : i ∈ A.waiting) :
    j.bill i = min ((C.site j).old i) (allowance S : ℤ) := by
  obtain ⟨hy,_,he⟩ := ht.sites _ (hc.listed hj)
  have ha := hy.legal i (he.symm ▸ hi)
  rw [Check.bill,hc.checks j hj i,Nat.cast_min,Int.toNat_of_nonneg ha]

theorem ref (hc : C.Released G A w t D S H) (ht : Licensed G A L h t) :
    Reference C.graph C.start C.finish A.waiting A.opened (marking A.start) A.target
      C.script H := by
  refine ⟨hc.route,hc.relaxed,?_⟩
  intro u j v he i hi hn
  rw [hc.bill ht (Register.contains_stop he) i hi,← (hc.access u j v he i hi hn).2]
  exact min_le_left _ _

theorem prepared (hc : C.Released G A w t D S H)
    (ht : Licensed G A L h t)
    (ha : A.Good G s h U) (hn : G.length * D^d ≤ s)
    (hv : BoundUpdates G s) (hl : t.length ≤ s) (hs : s ≤ S) :
    (C.slice A).part.Prepared G s s S s H := by
  have hd := hs.trans (show S ≤ allowance S from Nat.le_self_pow (by decide) _)
  have hw : BoundUpdates C.graph s := fun e h => hv (projectArc C.project e) (hc.project e h)
  have hm := hc.size.le.trans hn
  exact ⟨hc.project,native_graphs _ _ _ hm hw,hm.trans hd,fun _ h i => (hw _ h i).trans hd,
    hc.times.le.trans (hl.trans hs),fun j hj i => (hc.checks j hj i).le.trans (min_le_right ..),
    fun i hi => Int.ofNat_le.mpr (ha.entry _ hi),
    fun i _ => (ha.target _).trans (Int.ofNat_le.mpr hd),hc.ref ht⟩

theorem proposed (hc : C.Released G A w t D S H)
    (ht : Licensed G A L h t)
    (ha : A.Good G s h U) (hn : G.length * D^d ≤ s)
    (hv : BoundUpdates G s) (hl : t.length ≤ s) (hs : s ≤ S)
    (hR : ContainsSites R t) (hj : A.waiting ⊆ J) :
    (C.slice A).Proposed G J R s H S D := by
  refine ⟨hc.prepared ht ha hn hv hl hs,fun _ hu _ => hc.residue _ (Register.script hu),
    hc.times.le.trans hl,?_,Finset.sdiff_subset,hj⟩
  intro j hm
  have hy := hc.listed hm
  obtain ⟨_,hg,h₀⟩ := ht.sites _ hy
  exact ⟨hR _ hy,hg,hc.control _ hm,h₀,fun u v h i hi hn =>
    ⟨(hc.access u j v h i hi hn).1,(hc.bill ht hm _ hi).ge⟩⟩

end CheckList.Released
end VASS.Ordinary.Raw.Terminal
