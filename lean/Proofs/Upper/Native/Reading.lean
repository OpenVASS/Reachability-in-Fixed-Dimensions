import Statements.Native
import Proofs.Upper.Graph.Components
import Proofs.Upper.Eliminate.Restore

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

theorem changes_effect (h : changes u = changes v) : effect u = effect v := by
  funext i
  have he := congrArg (fun l => (List.map (fun b : Row d => b i) l).sum) h
  simp only [changes,List.map_map] at he
  exact he

theorem changes_length (h : changes u = changes v) : u.length = v.length := by
  simpa [changes] using congrArg List.length h

theorem changes_project (B : ℕ) (w : List (Arc d)) :
    changes (w.map (Store.project B)) = changes w := by
  unfold changes;rw [List.map_map];rfl

def FitsStore (B : ℕ) (i : Fin d) (z : ℤ) (w : List (Arc d)) :=
  ∀ u v, w = u ++ v → (z + effect u i).natAbs ≤ B

theorem FitsStore.transfer {z : ℤ} (h : FitsStore B i z w) (he : changes u = changes w) :
    FitsStore B i z u := by
  rintro a b rfl
  have he' : changes w = changes a ++ changes b := by rw [← he,changes,List.map_append];rfl
  obtain ⟨a',b',hw,ha,_⟩ := List.map_eq_append_iff.mp he'
  rw [← changes_effect (u := a') (v := a) ha]
  exact h _ _ hw

theorem fit_product (h : Walk (Store.product G (Eliminate.unit i) B) p w q) :
    FitsStore B i (Store.value B p) w ∧
      Store.value B q = Store.value B p + effect w i := by
  have he {r : ℕ} {v : List (Arc d)} (h : Walk (Store.product G (Eliminate.unit i) B) p v r) :
      Store.value B r = Store.value B p + effect v i := by
    simpa only [cost,Eliminate.pair_unit] using
      Store.store_cost (G := G) (f := Eliminate.unit i) (B := B) (List.Subset.refl _) h
  refine ⟨?_,he h⟩
  rintro u v rfl
  obtain ⟨s,hu,_⟩ := h.cut
  rw [← he hu]
  exact Store.value_bound ..

theorem make_product (h : Walk G p w q) (i : Fin d) {z : ℤ} (hb : FitsStore B i z w) :
    ∃ u, Walk (Store.product G (Eliminate.unit i) B) (Store.pack B p z) u
      (Store.pack B q (z + effect w i)) ∧ changes u = changes w := by
  induction h generalizing z with
  | nil => simp only [effect_nil,add_zero];exact ⟨[],.nil _,rfl⟩
  | @cons a w q ha hw ih =>
    have hz : z.natAbs ≤ B := by simpa using hb [] _ rfl
    have hg : (z + pairing (Eliminate.unit i) a.change).natAbs ≤ B := by
      simpa using hb [a] w rfl
    have hf : FitsStore B i (z + a.change i) w := by
      rintro u v rfl
      rw [add_assoc,← effect_cons]
      exact hb (a::u) v rfl
    obtain ⟨u,hu,he⟩ := ih hf
    have hu' := Store.lift_mem (f := Eliminate.unit i) ha hz hg
    let e := Store.liftArc (Eliminate.unit i) B a z
    refine ⟨e::u,?_,congrArg (List.cons a.change) he⟩
    rw [effect_cons,← add_assoc]
    apply Walk.cons hu'
    simpa only [Store.liftArc,Eliminate.pair_unit] using hu

end VASS.Ordinary.Travel
