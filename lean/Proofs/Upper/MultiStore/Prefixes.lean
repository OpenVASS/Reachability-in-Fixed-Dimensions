import Proofs.Upper.MultiStore.Project
import Proofs.Upper.Graph.Product

namespace VASS.Ordinary.MultiStore

variable {d B : ℕ} {G H w : List (Arc d)} {f : Row d} {fs : List (Row d)}
    {p q : ℕ} {a : Arc d} {x y : Config d}

def Checked (B : ℕ) (f : Row d) (x : Config d) (w : List (Arc d)) :=
  ∀ u v, w = u ++ v → (Linear.read f x.stock + cost f u).natAbs ≤ B

theorem checked_iff (h : Run G x w y) :
    Store.InBox G f B x w ↔ Checked B f x w := by
  constructor
  · intro hb u v he
    subst w
    obtain ⟨z,hz,_⟩ := h.cut
    rw [← hz.cost_eq];exact hb u v z rfl hz
  · intro hc u v z he hz
    rw [hz.cost_eq];exact hc u v he

theorem stock_lift (B : ℕ) (x : Config d) (fs : List (Row d)) :
    (lift B x fs).stock = x.stock := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ih

theorem map_cons (fs : List (Row d)) (B : ℕ) (f : Row d) (w : List (Arc d)) :
    w.map (project B (f::fs)) = (w.map (Store.project B)).map (project B fs) := by
  rw [List.map_map];rfl

theorem checked_map (x : Config d) (w : List (Arc d)) (fs : List (Row d)) :
    Checked B f x (w.map (project B fs)) ↔ Checked B f (lift B x fs) w := by
  constructor
  · intro h u v he
    have ht := h (u.map (project B fs)) (v.map (project B fs)) (by rw [he,List.map_append])
    rw [cost,effect_project] at ht
    rw [stock_lift];exact ht
  · intro h u v he
    obtain ⟨u',v',hw,rfl,rfl⟩ := List.map_eq_append_iff.mp he
    rw [cost,effect_project]
    simpa only [stock_lift] using h u' v' hw

end VASS.Ordinary.MultiStore
