import Statements.GuardMap
import Proofs.Upper.Graph.Paths
import Proofs.Upper.Graph.Effects

namespace VASS.Ordinary.Raw.GuardMap

variable {d p q r k b L M N B R : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {a e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d}

theorem push (f : GuardMap d) (hw : Walk G p w q) :
    Walk (G.map f.edge) p (w.map f.edge) q :=
  hw.map id _ (fun _ h => List.mem_map_of_mem h) (fun _ => rfl) (fun _ => rfl)

theorem pull (hw : Walk (G.map f.edge) p w q) :
    ∃ u, Walk G p u q ∧ u.map f.edge = w := by
  induction hw with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons ha _ ih =>
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := ih
    exact ⟨a::u,Walk.cons (a := a) ha' hu,rfl⟩

theorem simple (f : GuardMap d) (hsub : w ⊆ G) : SimpleCycle (G.map f.edge) (w.map f.edge) ↔ SimpleCycle G w := by
  constructor
  · rintro ⟨⟨p,hp⟩,hn,hs⟩
    have h : ∀ {p q}, Walk (G.map f.edge) p (w.map f.edge) q → w ⊆ G → Walk G p w q := by
      intro p q h h'
      clear hp hn hs hsub
      induction w generalizing p with
      | nil => cases h; exact .nil _
      | cons a u ih =>
        obtain ⟨h₁,_,h₂⟩ := Walk.cons_iff.mp h
        exact Walk.cons_iff.mpr ⟨h₁,h' List.mem_cons_self,ih h₂ (List.cons_subset.mp h').2⟩
    exact ⟨⟨p,h hp hsub⟩,fun e => hn (by rw [e];rfl),by rw [List.map_map] at hs;exact hs⟩
  · rintro ⟨⟨p,hp⟩,hn,hs⟩
    exact ⟨⟨_,push _ hp⟩,fun e => hn (List.map_eq_nil_iff.mp e),by rw [List.map_map];exact hs⟩

theorem pull_cycle (hw : SimpleCycle (G.map f.edge) w) :
    ∃ u, SimpleCycle G u ∧ u.map f.edge = w := by
  obtain ⟨p,hp⟩ := hw.1
  obtain ⟨u,hu,rfl⟩ := pull hp
  exact ⟨_,(simple f hu.subset).mp hw,rfl⟩

theorem reading (hf : f.Sound G) (hw : Walk G p w q) (i : Fin d) :
    effect (w.map f.edge) (f.index i) + f.offset q i =
      f.weight i * effect w i + f.offset p i := by
  induction hw with
  | nil => simp
  | @cons a w q ha _ ih =>
    rw [List.map_cons,effect_cons,effect_cons,mul_add]
    change f.update a (f.index i) + _ + _ = _
    have := hf.step _ ha i
    omega

theorem closed (hf : f.Sound G) (hw : Walk G p w p) (i : Fin d) :
    effect (w.map f.edge) (f.index i) = f.weight i * effect w i :=
  add_right_cancel (reading hf hw i)

theorem inactive (hf : f.Sound G) (hw : Walk G p w q) (hi : f.index i ≠ i) :
    effect (w.map f.edge) i = 0 := by
  induction hw with
  | nil => simp
  | cons ha _ ih =>
    rw [List.map_cons,effect_cons,ih,add_zero]
    exact hf.unused _ ha i hi

end VASS.Ordinary.Raw.GuardMap
