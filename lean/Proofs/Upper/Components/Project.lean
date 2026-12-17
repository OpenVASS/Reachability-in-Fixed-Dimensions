import Statements.ComponentLevels
import Proofs.Upper.Components.Stored

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d Q E : ℕ} {G w : List (Arc d)} {J : Journey d} {p : ℕ}
    {x y : Config d} {K : Space d} {r : Representatives d}

theorem project_run (Q : ℕ) (h : Run J.graph x w y) :
    Run (projectVisit Q J).graph (projectConfig Q x) (w.map (Store.project Q))
      (projectConfig Q y) :=
  h.map _ _ (fun _ ha => List.mem_map_of_mem ha)
    (fun _ _ _ _ hf => ⟨congrArg (Store.control Q) hf.1,
      congrArg (Store.control Q) hf.2.1,hf.2.2⟩)

theorem project_control (h : (projectVisit Q J).instanceOf.control p) :
    ∃ i, J.instanceOf.control i ∧ Store.control Q i = p := by
  rcases h with rfl | rfl | ⟨a,ha,h⟩
  · exact ⟨_,Or.inl rfl,rfl⟩
  · exact ⟨_,Or.inr (Or.inl rfl),rfl⟩
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rcases h with rfl | rfl
  · exact ⟨_,Or.inr (Or.inr ⟨_,hb,Or.inl rfl⟩),rfl⟩
  · exact ⟨_,Or.inr (Or.inr ⟨_,hb,Or.inr rfl⟩),rfl⟩

theorem project_strong (h : J.instanceOf.stronglyConnected) (Q : ℕ) :
    (projectVisit Q J).instanceOf.stronglyConnected := by
  intro p q hp hq
  obtain ⟨i,hi,rfl⟩ := project_control hp
  obtain ⟨j,hj,rfl⟩ := project_control hq
  obtain ⟨w,hw⟩ := Instance.traffic h hi hj
  exact (hw.map (H := (projectVisit Q J).graph) (Store.control Q) (Store.project Q)
    (fun _ ha => List.mem_map_of_mem ha) (fun _ => rfl) (fun _ => rfl)).transitive

def backArc (t : ℕ → ℕ) (a : Arc d) : Arc d := ⟨t a.src,t a.dst,a.change⟩

def backConfig (t : ℕ → ℕ) (x : Config d) : Config d := ⟨t x.pc,x.stock⟩

theorem project_exact (he : Embedded G Q J) (a b : Fin d → ℕ) (v : List (Arc d)) :
    Run (projectVisit Q J).graph (atStock (projectVisit Q J).start a)
      v (atStock (projectVisit Q J).finish b) ↔
    ∃ u, Run J.graph (atStock J.start a) u (atStock J.finish b) ∧
      u.map (Store.project Q) = v := by
  obtain ⟨t,ht⟩ := he.2.2.2
  constructor
  · intro h
    have hb : ∀ e ∈ (projectVisit Q J).graph,
        backArc t e ∈ J.graph ∧ Store.project Q (backArc t e) = e := by
      intro e he'
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he'
      have hs := ht g.src (Or.inr (Or.inr ⟨_,hg,Or.inl rfl⟩))
      have hd := ht g.dst (Or.inr (Or.inr ⟨_,hg,Or.inr rfl⟩))
      have hi : backArc t (Store.project Q g) = g := by simp [backArc,Store.project,hs,hd]
      rw [hi];exact ⟨hg,rfl⟩
    have hr := h.map (H := J.graph) (backConfig t) (backArc t) (fun e hg => (hb e hg).1)
      (fun _ _ _ _ hf => ⟨congrArg t hf.1,congrArg t hf.2.1,hf.2.2⟩)
    simp only [backConfig,atStock,projectVisit,projectConfig,ht J.start.pc (Or.inl rfl),
      ht J.finish.pc (Or.inr (Or.inl rfl))] at hr
    refine ⟨_,hr,?_⟩
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun e hg => (hb e (h.subset hg)).2).trans (List.map_id _)
  · rintro ⟨u,hu,rfl⟩
    exact project_run (J := J) Q hu

end VASS.Ordinary.Journey
