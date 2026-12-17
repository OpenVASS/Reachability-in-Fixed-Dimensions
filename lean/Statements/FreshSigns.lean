import Statements.SupportedMiddle

/-! HD §1, applied to both actual sweeps. Only the homogeneous
space and the current lower scale enter the threshold. The
direction is a sign witness, with no executability assertion. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L s h U M B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F : Journey d} {H K : Space d} {J V W : Finset (Fin d)} {i : Fin d}
  {A : Middle d} {C : Chunk d} {t : List (Chunk d)}

def silentSpace (H : Space d) (W : Finset (Fin d)) : Space d where
  carrier := {z | z ∈ H ∧ ∀ i ∈ W, z i = 0}
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨H.add_mem ha hb,fun i hi => by simp [ha' i hi,hb' i hi]⟩
  zero_mem' := ⟨H.zero_mem,fun _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    exact ⟨H.smul_mem c ha,fun i hi => by simp [ha' i hi]⟩

structure Directions (H : Space d) (J : Finset (Fin d)) (B : ℕ) (t : List (Chunk d)) : Prop where
  sets : ∀ C ∈ t, C.waiting ⊆ J
  support : ∀ C ∈ t, Supported (J \ C.waiting) (silentSpace H C.waiting)
  signs : ∀ C ∈ t, ∃ a : Stocking d, Linear.Bounded B a ∧
    liftMark a ∈ silentSpace H C.waiting ∧ Available (J \ C.waiting) (liftMark a)

def FreshSigns : Prop :=
  ∃ b, ∀ {d : ℕ} (F : Journey d) (H : Space d) (J W V : Finset (Fin d))
    (L s h U : ℕ) (A : Middle d),
    d ≤ L → Framed F H L → Supported J H → W ⊆ J → V ⊆ J → A.Cut F W V s h U →
    let B := elementary b (L+s)
    B < h →
    (∃ i ∈ J \ W, F.start.stock i ≤ B) ∨
    (∃ i ∈ J \ V, F.finish.stock i ≤ B) ∨
    (Directions H J B A.left ∧ Directions H J B A.right)

end VASS.Ordinary.Raw.Terminal
