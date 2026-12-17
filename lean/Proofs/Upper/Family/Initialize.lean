import Proofs.Upper.Family.Same

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [DecidableEq I] [Fintype I] {y : (j : I) → Bodies d s c j → ℝ}

variable {B : ℕ}

theorem Solves.init (h : F.Solves S B) (hi : F.Initialize) (hne : i ∉ S) :
    (F.attach S i).Initialized := by
  obtain ⟨a,ha,_,hs⟩ := h
  let x : X → ℝ := fun j => a j
  obtain ⟨u,hu,hp,hl,hr,hm,hother⟩ := hi i x ha.real
  let b (j : I) : Bodies d s c j → ℕ :=
    if h : j ∈ S then (hs j h).choose else 0
  let y (j : I) (q : Bodies d s c j) : ℝ := b j q
  have hy (k : ↥S) : RealStrict (F.part k.val).equations (F.part k.val).outputs
      (Sum.elim x (y k.val)) := by
    have ht : Strict (F.part k.val).equations (F.part k.val).outputs
        (Sum.elim a (b k.val)) := by
      rw [show b k.val = _ from dif_pos k.property]
      exact (hs k.val k.property).choose_spec.2
    have he : Sum.elim x (y k.val) =
        fun q => ((Sum.elim a (b k.val) q : ℕ) : ℝ) := by
      funext q;cases q <;> rfl
    rw [he];exact ht.real
  have hsame (k : ↥S) := hother k.val fun e => hne (e ▸ k.property)
  refine ⟨joint u y,?_,?_,?_,?_⟩
  · refine ⟨joint_nonneg hu.1 (fun j q => Nat.cast_nonneg _),?_,?_⟩
    · rintro (j | ⟨k,j⟩)
      · rw [read_exterior];exact hu.2.1 j
      · rw [read_local,(hsame k).equations];exact (hy k).2.1 j
    · rintro (t | t | ⟨k,t⟩)
      · rw [read_mark];exact hu.2.2 t
      · rw [read_side];exact hp.2 t
      · rw [read_test,(hsame k).outputs];exact (hy k).2.2 t
  · rw [read_left];exact hl
  · rw [read_right];exact hr
  · rw [read_left,read_right];exact hm

end VASS.Linear.Ordered.Family
