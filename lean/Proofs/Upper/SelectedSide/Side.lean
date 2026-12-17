import Proofs.Upper.SelectedSide.Staged

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L U B M N E X s h D S T p q : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W V F : Finset (Fin d)} {A : Chunk d} {a : Arc d} {H : Space d}
  {t us vs : List (Site d)} {Y : Site d} {cs : List (Chunk d)}
  {Z : MovementPlan d} {m n : List (MovementPlan d)} {α : Stock d}

theorem MovementPlan.Tests.enlarge (ht : Tests J N α m) (hn : N ≤ E) :
    Tests J E α m := by
  induction m generalizing α with
  | nil => trivial
  | cons Z m ih =>
    have e : (N : ℝ) ≤ E := by exact_mod_cast hn
    exact ⟨fun i hi b c h => (neg_le_neg e).trans (ht.1 i hi b c h), ih ht.2⟩

theorem StagedSide.enlarge (ht : StagedSide G J x y cs M B N m) (hn : N ≤ E) :
    StagedSide G J x y cs M B E m := by
  have e : (N : ℝ) ≤ E := by exact_mod_cast hn
  exact ⟨ht.parts,ht.placed,ht.count,ht.ready,ht.tests.enlarge hn,fun i => (ht.finish i).trans e⟩

theorem SideStock.staged (ht : SideStock G J x y cs M B N m) (hs : Sweep G s h U W x w y cs) :
    StagedSide G J x y cs M B N m := by
  refine ⟨ht.parts,?_,ht.count,ht.ready,ht.tests,ht.finish⟩
  intro Z hz
  exact (ht.dated _ hz).staged (hs.parts _ (ht.parts ▸ List.mem_map_of_mem hz)).1

theorem selected_side : SelectedSide := by
  intro d G J W x y w cs s h U M E hs ht
  choose! f hf using ht
  let make (C : Chunk d) : MovementPlan d := ⟨C,f C⟩
  have he : (cs.map make).map MovementPlan.part = cs := by
    rw [List.map_map];exact List.map_id _
  have hp (Z) (hz : Z ∈ cs.map make) : Selected G (J \ Z.part.waiting) Z.part M E Z.sites := by
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hz
    exact hf _ hC
  have hc (Z) (hz : Z ∈ cs.map make) : MovementPlan.Charges J E M Z :=
    ⟨(hp _ hz).count,(hp _ hz).paid,(hp _ hz).finish⟩
  obtain ⟨hn,ht,hc'⟩ := MovementPlan.totals hs he hc
  refine ⟨_,he,fun _ hz => (hp _ hz).access,hn,?_,ht,hc'⟩
  intro Y hy
  obtain ⟨Z,hz,hm⟩ := List.mem_flatMap.mp hy
  exact ((hp _ hz).access.sites Y hm).1

theorem CoversClosed.space (hg : CoversClosed G H) : cycleSpace G ≤ H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨⟨p,hp⟩,_⟩,rfl⟩
  exact hg p u hp

theorem rankOn_le {K : Space d} (hg : K ≤ H) (W : Finset (Fin d)) :
    rankOn K W ≤ rankOn H W := dim_le (Submodule.map_mono hg)

end VASS.Ordinary.Raw.Terminal
