import Proofs.Upper.ProjectedStack.Step

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

namespace Pops

theorem at_nil (h : Walk G p [] q) : p = q := by cases h;rfl

theorem make (hm : G.length ≤ M) (hz : ∀ p t, Walk G p t p → Restores W t)
    (hw : Walk G x.pc w q) (hg : Legal W (marking x) w) :
    ∃ cs r, Pops G W x M w cs r ∧ Walk G x.pc r q ∧ (r.map Arc.src ++ [q]).Nodup := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    have h : x.pc = q := at_nil hw
    subst q
    exact ⟨[],[],.nil,.nil _,by simp⟩
  | append_singleton w a ih =>
    obtain ⟨q',hw',hnext⟩ := hw.cut
    obtain ⟨rfl,ha,he⟩ := Walk.cons_iff.mp hnext
    have he' : q = a.dst := (at_nil he).symm
    subst q
    obtain ⟨cs,r,hp,hr,hn⟩ := ih hw' (legal_cut hg).1
    obtain ⟨t,c,he,ht,hn,hc⟩ := extend hr hn ha
    have hl := (ht.length_le (List.nodup_append.mp hn).1).trans hm
    have hec := hz _ _ hc
    obtain ⟨ht',hc'⟩ := hp.guarded hg he hec
    exact ⟨_,_,.push hp he hl ht ht' ⟨hc,hc',hec⟩,ht,hn⟩

variable {fs : List (Row d)}

theorem down (hp : Pops (MultiStore.graph G U fs) W x M w cs r) :
    let f := MultiStore.project U fs
    Pops G W (MultiStore.forget U fs x) M (w.map f) (cs.map (List.map f)) (r.map f) := by
  let f := MultiStore.project U fs
  induction hp with
  | nil => exact .nil
  | @push w cs r t c a hp he hl ht hg hc ih =>
    have h : r.map f ++ [f a] = t.map f ++ c.map f := by
      simpa only [List.map_append,List.map_cons,List.map_nil] using congrArg (List.map f) he
    have ht' := MultiStore.down_walk (G := G) (B := U) (fs := fs) (List.Subset.refl _) ht
    have hc' := MultiStore.down_walk (G := G) (B := U) (fs := fs) (List.Subset.refl _) hc.trace
    dsimp only
    rw [List.map_append,List.map_append]
    refine .push ih h (by rw [List.length_map];exact hl) ht'
      (relabel_legal.mpr hg) ⟨hc',?_,?_⟩
    · have e := MultiStore.effect_project U fs (w++[a])
      simp only [List.map_append,List.map_cons,List.map_nil] at e
      rw [e]
      exact relabel_legal.mpr hc.legal
    · exact fun i hi => by rw [MultiStore.effect_project];exact hc.zero i hi

end Pops
end VASS.Ordinary.Raw.Terminal
