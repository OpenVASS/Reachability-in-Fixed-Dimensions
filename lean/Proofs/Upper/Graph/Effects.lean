import Proofs.Upper.Graph.Paths
import Proofs.Upper.Linear.Read

/-! Integer displacements and readings along genuine runs. -/

namespace VASS.Ordinary

variable {d : ℕ} {G u v w : List (Arc d)} {x y : Config d}

@[simp] theorem effect_nil (i : Fin d) : effect [] i = 0 := by simp [effect]

@[simp] theorem effect_cons (a : Arc d) (w : List (Arc d)) (i : Fin d) :
    effect (a::w) i = a.change i + effect w i := by simp [effect]

theorem effect_append (u v : List (Arc d)) (i : Fin d) :
    effect (u ++ v) i = effect u i + effect v i := by simp [effect]

theorem effect_perm (h : u.Perm v) : effect u = effect v :=
  funext fun i => (h.map fun a : Arc d => a.change i).sum_eq

theorem pairing_add (f a b : Row d) :
    pairing f (fun i => a i + b i) = pairing f a + pairing f b := by
  simp [pairing,mul_add,Finset.sum_add_distrib]

@[simp] theorem cost_nil (f : Row d) : cost f [] = 0 := by simp [cost,pairing]

@[simp] theorem cost_cons (f : Row d) (a : Arc d) (w : List (Arc d)) :
    cost f (a::w) = pairing f a.change + cost f w := by
  simp [cost,pairing,mul_add,Finset.sum_add_distrib]

theorem cost_append (f : Row d) (u v : List (Arc d)) :
    cost f (u ++ v) = cost f u + cost f v := by
  simp [cost,pairing,effect_append,mul_add,Finset.sum_add_distrib]

theorem cost_perm (f : Row d) (h : u.Perm v) : cost f u = cost f v :=
  congrArg (pairing f) (effect_perm h)

theorem Run.effect_eq (h : Run G x w y) (i : Fin d) :
    (y.stock i : ℤ) = x.stock i + effect w i := by
  induction h with
  | nil => simp
  | cons _ hf _ ih => rw [ih,hf.2.2,effect_cons,add_assoc]

theorem Run.cost_eq (h : Run G x w y) (f : Row d) :
    Linear.read f y.stock = Linear.read f x.stock + cost f w := by
  unfold Linear.read cost pairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.effect_eq,mul_add]

theorem Arc.Fires.reading {a : Arc d} (h : a.Fires x y) (f : Row d) :
    Linear.read f y.stock = Linear.read f x.stock + pairing f a.change := by
  simpa using (Run.single (G := [a]) (by simp) h).cost_eq f

theorem Run.unique {z : Config d} (h : Run G x w y) (g : Run G x w z) : y = z := by
  induction h generalizing z with
  | nil => cases g;rfl
  | cons _ hf _ ih =>
    cases g with
    | cons _ he hg =>
      obtain rfl := hf.unique he
      exact ih hg

theorem Run.cut_unique {s : Config d} (h : Run G x (u ++ v) y) (g : Run G x u s) :
    Run G s v y := by
  obtain ⟨t,ht,e⟩ := h.cut
  rwa [g.unique ht]

end VASS.Ordinary
