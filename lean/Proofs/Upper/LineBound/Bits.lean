import Proofs.Upper.Gap.Test

/-! Two sizes for arithmetic after a store. The coefficients and
fixed words have polynomial bit size. The dimensions of the linear
systems have polynomial value. -/

namespace VASS.Ordinary.Raw.Bits

structure Input where
  bits : ℕ
  dim : ℕ
  large : 6 ≤ bits
  le : dim ≤ bits

open Input Chain

def Small (f : Input → ℕ) := ∃ a : ℕ, ∀ x, f x ≤ x.bits^a

def Wide (f : Input → ℕ) := ∃ g, Small g ∧ ∀ x, f x ≤ 2^(g x)

variable {f g h : Input → ℕ}

theorem Small.bits : Small Input.bits := ⟨1,by simp⟩
theorem Small.dim : Small Input.dim := ⟨1,by simpa using Input.le⟩
theorem Small.const (n : ℕ) : Small (fun _ => n) :=
  ⟨n,fun x => (Gap.exp _).trans (Nat.pow_le_pow_left (by have := x.large;omega) _)⟩
theorem Small.power (n : ℕ) : Small (fun x => x.bits^n) := ⟨n,fun _ => le_rfl⟩

theorem Small.lower (hf : Small f) (hl : ∀ x, g x ≤ f x) : Small g := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun x => (hl x).trans (ha x)⟩

theorem Small.add (hf : Small f) (hg : Small g) : Small (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun x => ?_⟩
  have := x.large
  have hp : 0 < x.bits := by omega
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ x.bits by omega))
  rw [mul_two]
  exact Nat.add_le_add ((ha x).trans (Nat.pow_le_pow_right hp (by omega)))
    ((hb x).trans (Nat.pow_le_pow_right hp (by omega)))

theorem Small.mul (hf : Small f) (hg : Small g) : Small (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => by rw [pow_add];exact Nat.mul_le_mul (ha x) (hb x)⟩

theorem Small.pair (hf : Small f) (hg : Small g) :
    ∃ c, ∀ x : Input, f x ≤ x.bits^c ∧ g x ≤ x.bits^c := by
  obtain ⟨a,ha⟩ := hf.add hg
  exact ⟨a,fun x => by have : f x + g x ≤ x.bits^a := ha x;omega⟩

theorem Small.wide (hf : Small f) : Wide f := ⟨f,hf,fun _ => Gap.exp _⟩
theorem Small.exp (hf : Small f) : Wide (fun x => 2^(f x)) := ⟨f,hf,fun _ => le_rfl⟩

theorem Wide.const (n : ℕ) : Wide (fun _ => n) := (Small.const n).wide

theorem Wide.lower (hf : Wide f) (hl : ∀ x, g x ≤ f x) : Wide g := by
  obtain ⟨a,ha,hb⟩ := hf
  exact ⟨a,ha,fun x => (hl x).trans (hb x)⟩

theorem Wide.mul (hf : Wide f) (hg : Wide g) : Wide (fun x => f x * g x) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,h'⟩ := hg
  exact ⟨_,ha.add hb,fun x => by rw [pow_add];exact Nat.mul_le_mul (h x) (h' x)⟩

theorem Wide.add (hf : Wide f) (hg : Wide g) : Wide (fun x => f x + g x) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,h'⟩ := hg
  refine ⟨_,(ha.add hb).add (.const 1),fun x => ?_⟩
  rw [pow_succ,mul_two]
  exact Nat.add_le_add ((h x).trans (Gap.exp_mono (by omega)))
    ((h' x).trans (Gap.exp_mono (by omega)))

theorem Wide.pow (hf : Wide f) (hg : Small g) : Wide (fun x => (f x)^(g x)) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨_,ha.mul hg,fun x => by rw [pow_mul];exact Nat.pow_le_pow_left (h x) _⟩

theorem Wide.bound (hf : Wide f) : ∃ c, ∀ x : Input, f x ≤ 2^(x.bits^c) := by
  obtain ⟨a,⟨c,hc⟩,h⟩ := hf
  exact ⟨c,fun x => (h x).trans (Gap.exp_mono (hc x))⟩

end VASS.Ordinary.Raw.Bits
