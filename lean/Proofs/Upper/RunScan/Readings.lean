import Statements.RunScan
import Proofs.Upper.FirstHit.Earliest
import Proofs.Upper.Accounting.Progress
import Proofs.Upper.Preparation.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


namespace Chunk

variable {i : Fin d}

def readings (x : Config d) (w : List (Arc d)) :=
  (List.range (w.length+1)).map fun n i => ((x.stock i : ℤ) + effect (w.take n) i).toNat

theorem limited (h : ∀ a ∈ readings x w, a i ≤ M) : Limited G x w i M := by
  rintro u v z rfl hu
  have e := h _ (List.mem_map.mpr ⟨u.length,List.mem_range.mpr (by simp),rfl⟩)
  simpa [← hu.effect_eq] using e

theorem reaches (hw : Run G x w y) (h : ∃ a ∈ readings x w, M ≤ a i) :
    Reaches (fun i => x.stock i) w i M := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp ha
  have heq : w = w.take n ++ w.drop n := (List.take_append_drop ..).symm
  obtain ⟨z,hz,_⟩ := Run.cut (heq ▸ hw : Run G x (w.take n ++ w.drop n) y)
  refine ⟨_,_,heq,?_⟩
  simpa [← hz.effect_eq] using he

theorem missed (h : ¬Reaches (fun i => x.stock i) w i M) : Limited G x w i (M+L) := by
  intro u v z he hu
  have e : (x.stock i : ℤ) + effect u i < M := lt_of_not_ge (fun g => h ⟨u,v,he,g⟩)
  rw [← hu.effect_eq] at e
  omega

theorem limit (h : Before (fun i => x.stock i) w i M) (hx : x.stock i ≤ M)
    (hv : BoundUpdates G L) : Limited G x w i (M+L) := by
  rintro u v z rfl hu
  cases v with
  | cons a v =>
    have e := h u a v rfl
    rw [← hu.effect_eq] at e
    omega
  | nil =>
    rw [List.append_nil] at h
    cases u using List.reverseRecOn with
    | nil => cases hu;omega
    | append_singleton u a =>
      obtain ⟨t,ht,he⟩ := hu.cut
      have hi := h u a [] rfl
      rw [← ht.effect_eq] at hi
      have hz := he.stock_le i L (fun _ e => hv _ e i)
      simp only [List.length_singleton,one_mul] at hz
      omega

theorem join (hu : Run G x u y) (ha : Limited G x u i M) (hb : Limited G y v i M) :
    Limited G x (u ++ v) i M := by
  intro a b z he hz
  rcases List.append_eq_append_iff.mp he with ⟨t,rfl,ht⟩|⟨t,ht,_⟩
  · exact hb _ _ _ ht (hz.cut_unique hu)
  · exact ha _ _ _ ht hz

end Chunk
end VASS.Ordinary.Raw.Terminal
