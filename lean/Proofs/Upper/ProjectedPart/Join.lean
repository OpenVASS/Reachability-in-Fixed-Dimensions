import Statements.ProjectedPart
import Proofs.Upper.PoolRoute.Theorem
import Proofs.Upper.ReleaseCuts.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d B E L M U N p q s h : ℕ} {G w u v : List (Arc d)}
  {W F K D : Finset (Fin d)} {A : Chunk d} {x y z : Config d}
  {t r : List (Site d)} {Y : Site d} {a : Arc d} {H : Space d}
  {P : Portion d} {ps : List (Portion d)} {b : Row d}

theorem Site.Ready.increase (h : Y.Ready L) (hle : L ≤ M) : Y.Ready M := by
  refine ⟨h.length.trans hle,fun _ e i => (h.updates _ e i).trans hle,h.legal,?_⟩
  rcases h.offered with ho|⟨hf,hc⟩
  · exact .inl ho
  exact .inr ⟨hf,hc.enlarge hle⟩

theorem Placement.increase (ht : Placement G W F L x w y t) (hle : L ≤ M) :
    Placement G W F M x w y t := by
  induction ht with
  | nil => exact .nil _
  | edge ha hf _ ih => exact .edge ha hf ih
  | stop hr hg hw hh hp hm _ ih => exact .stop (hr.increase hle) hg hw hh hp hm ih

theorem Placement.sites (ht : Placement G W F L x w y t) :
    ∀ Y ∈ t, Y.Ready L ∧ Y.graph ⊆ G ∧ Y.test = W := by
  induction ht with
  | nil => simp
  | edge _ _ _ ih => exact ih
  | stop hr hg hw _ _ _ _ ih =>
    intro Y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hr,hg,hw⟩
    exact ih _ hy

theorem Placed.increase (ht : Placed G W L ps t) (hle : L ≤ M) :
    Placed G W M ps t := by
  induction ht with
  | nil => exact .nil
  | cons hx hy hm hw _ ih => exact .cons hx hy hm (hw.increase hle) ih

theorem Placed.sites (ht : Placed G W L ps t) :
    ∀ Y ∈ t, Y.Ready L ∧ Y.graph ⊆ G ∧ Y.test = W := by
  induction ht with
  | nil => simp
  | cons _ _ _ hw _ ih =>
    intro Y hy
    rcases List.mem_append.mp hy with he|he
    · exact hw.sites _ he
    exact ih _ he

theorem Portions.place (h : Portions G B p q b w F K ps)
    (hr : Run G x w y) (hx : x.pc = p) (hm : marking x = b)
    (hf : F ⊆ W) (hu : Below W (marking x) w U) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) :
    ∃ t, Placed G W (routeCap d L B) ps t ∧ t.length ≤ ps.length * (storedSize d L B + 1) ∧
      Matched w (ps.length * routeError d L B U) t := by
  induction h generalizing x with
  | nil =>
    refine ⟨[],.nil,by simp,?_⟩
    simpa using (Matched.nil (d := d))
  | @cons P ps q w K hp _ ih =>
    obtain ⟨z,hz,hr'⟩ := hr.cut
    have he : z.pc = P.finish := Heights.unique hz.walk (hx.symm ▸ hp.walk)
    have he' : marking z = P.exit := by
      funext i
      rw [Portion.exit,← hm,Pi.add_apply]
      exact hz.effect_eq i
    obtain ⟨t,ht,hc,he₁⟩ := pool_route _ _ _ _ _ _ _ _ _ hl hv hz hf
      (hm.symm ▸ hp.bound) (Placement.init hu)
    obtain ⟨r,hs,hn,he₂⟩ :=
      ih hr' he he' (hp.subset.trans hf) (Placement.next hu hz)
    refine ⟨t ++ r,.cons hx he hm ht hs,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hn hc
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact he₁.append he₂

end VASS.Ordinary.Raw.Terminal
