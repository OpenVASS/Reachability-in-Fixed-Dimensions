import Statements.Ordinary

/-! A prefix-sum characterization using only the ordinary model.
The control condition and arithmetic sums do not refer to its step relation. -/

namespace VASS.Ordinary.PrefixSemantics

variable {d : ℕ}

/-- The edges belong to the input list and form a path from p to q. -/
def Controls (G : List (Arc d)) (p : ℕ) : List (Arc d) → ℕ → Prop
  | [], q => p = q
  | a :: w, q => a ∈ G ∧ p = a.src ∧ Controls G a.dst w q

def effect (w : List (Arc d)) (i : Fin d) : ℤ :=
  (w.map fun a => a.change i).sum

private theorem effect_cons (a : Arc d) (w : List (Arc d)) (i : Fin d) :
    effect (a :: w) i = a.change i + effect w i := rfl

private theorem config_eq {x y : Config d} (hp : x.pc = y.pc)
    (hs : ∀ i, x.stock i = y.stock i) : x = y := by
  cases x with
  | mk p a =>
    cases y with
    | mk q b =>
      change p = q at hp
      subst q
      exact congrArg (Config.mk p) (funext hs)

theorem run_iff {G : List (Arc d)} {x y : Config d} {w : List (Arc d)} :
    Run G x w y ↔
      Controls G x.pc w y.pc ∧
      (∀ (u v : List (Arc d)), w = u ++ v →
        ∀ i, 0 ≤ (x.stock i : ℤ) + effect u i) ∧
      (∀ i, (y.stock i : ℤ) = (x.stock i : ℤ) + effect w i) := by
  constructor
  · intro h
    induction h with
    | nil x =>
      refine ⟨rfl, ?_, fun i => by simp [effect]⟩
      intro u v h i
      have hu : u = [] := (List.append_eq_nil_iff.mp h.symm).1
      subst u
      simp [effect]
    | @cons x z y a w ha hf _ ih =>
      obtain ⟨hctrl, hp, he⟩ := ih
      refine ⟨⟨ha, hf.1, ?_⟩, ?_, ?_⟩
      · rw [← hf.2.1]
        exact hctrl
      · intro u v h i
        cases u with
        | nil => simp [effect]
        | cons b u =>
          change a :: w = b :: (u ++ v) at h
          obtain ⟨rfl, htail⟩ := List.cons.inj h
          simpa only [hf.2.2 i, effect_cons, add_assoc] using hp u v htail i
      · intro i
        simpa only [hf.2.2 i, effect_cons, add_assoc] using he i
  · induction w generalizing x with
    | nil =>
      rintro ⟨hctrl, _, he⟩
      have hxy : x = y := config_eq hctrl fun i => by
        have hi := he i
        change (y.stock i : ℤ) = (x.stock i : ℤ) + 0 at hi
        omega
      rw [← hxy]
      exact Run.nil x
    | cons a w ih =>
      rintro ⟨⟨ha, hx, hctrl⟩, hp, he⟩
      let z : Config d := ⟨a.dst, fun i => ((x.stock i : ℤ) + a.change i).toNat⟩
      have hnonneg (i : Fin d) : 0 ≤ (x.stock i : ℤ) + a.change i := by
        have hi := hp [a] w rfl i
        simpa [effect] using hi
      have hstock (i : Fin d) : (z.stock i : ℤ) = (x.stock i : ℤ) + a.change i :=
        Int.toNat_of_nonneg (hnonneg i)
      refine Run.cons ha ⟨hx, rfl, hstock⟩ (ih ⟨hctrl, ?_, ?_⟩)
      · intro u v h i
        have hp' := hp (a :: u) v (congrArg (List.cons a) h) i
        simpa only [hstock i, effect_cons, add_assoc] using hp'
      · intro i
        simpa only [hstock i, effect_cons, add_assoc] using he i

end VASS.Ordinary.PrefixSemantics
