import Proofs.Upper.ProjectedStack.Cuts
import Proofs.Upper.Entrance.Cut

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

namespace Pops

theorem extend (hw : Walk G p w a.src) (hn : (w.map Arc.src ++ [a.src]).Nodup) (ha : a ∈ G) :
    ∃ t c, w ++ [a] = t ++ c ∧ Walk G p t a.dst ∧ (t.map Arc.src ++ [a.dst]).Nodup ∧
      Walk G a.dst c a.dst := by
  by_cases he : a.dst ∈ w.map Arc.src ++ [a.src]
  · obtain ⟨t,r,rfl,ht,hr⟩ := hw.endpoint he
    rw [List.map_append,List.append_assoc,List.nodup_append] at hn
    refine ⟨t,r++[a],List.append_assoc ..,ht,List.nodup_append.mpr ⟨hn.1,by simp,?_⟩,
      hr.append (.single ha)⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact hn.2.2 _ hp _ hr.start
  · refine ⟨w++[a],[],by simp,hw.append (.single ha),?_,.nil _⟩
    rw [List.map_append,List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨he,hn⟩

theorem guarded (hp : Pops G W x M w cs r)
    (hg : Legal W (marking x) (w ++ [a])) (he : r ++ [a] = t ++ c)
    (hz : Restores W c) :
    Legal W (marking x) t ∧ Legal W (marking x + effect (w ++ [a])) c := by
  have hl := hp.legal.append ((legal_cut hg).2.increase
    (y := marking x + effect r) (fun i hi => by simp [hp.same i hi]))
  rw [he] at hl
  obtain ⟨ht,hc⟩ := legal_cut hl
  refine ⟨ht,hc.increase ?_⟩
  intro i hi
  have e := congrArg (fun a => effect a i) he
  simp only [effect_append,hp.same i hi,hz i hi,add_zero] at e
  simp only [Pi.add_apply,effect_append,e,le_refl]

end Pops
end VASS.Ordinary.Raw.Terminal
