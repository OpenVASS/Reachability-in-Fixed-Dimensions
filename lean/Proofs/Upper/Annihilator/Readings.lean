import Proofs.Upper.Annihilator.Space

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Finset

variable {d l r D L M S p q : ℕ} {G w : List (Arc d)}
  {J : Finset (Fin d)} {A : Spine d l r} {c : ℕ → Row d}
  {x y u v : Stocking d} {s t : List (Stage d)} {F : Fin d → Row d}

namespace Spine

theorem level_iff (hf : Defines F A.space) :
    InSpace A.matrix (fun i => (y i : ℤ) - x i - (c q i - c p i)) ↔
      ∀ j, read (F j) x - read (F j) y = charge (F j) (fun i => c p i - c q i) := by
  rw [← agree,hf]
  apply forall_congr'
  intro j
  rw [evaluate_lift,Int.cast_eq_zero]
  simp only [charge,Linear.read,mul_sub,sum_sub_distrib]
  omega

theorem Potential.level (hp : A.Potential G c) (h : Run G ⟨p,x⟩ w ⟨q,y⟩) :
    InSpace A.matrix (fun i => (y i : ℤ) - x i - (c q i - c p i)) := by
  convert hp.space h.walk using 1
  funext i
  have he : (y i : ℤ) = x i + effect w i := h.effect_eq i
  dsimp only
  omega

theorem SameLevel.transport (hl : SameLevel F x y u v) (hf : Defines F A.space)
    (hp : A.Potential G c) (h : Run G ⟨p,x⟩ w ⟨q,y⟩) :
    InSpace A.matrix (fun i => (v i : ℤ) - u i - (c q i - c p i)) := by
  apply (level_iff hf).mpr
  exact fun j => (hl j).trans ((level_iff hf).mp (hp.level h) j)

theorem Potential.bound (hp : A.Potential G c) (hf : Defines F A.space)
    (hF : Fits (minorSize d M) F) (hc : ∀ p i, (c p i).natAbs ≤ L)
    (h : Run G ⟨p,x⟩ w ⟨q,y⟩) (j : Fin d) :
    (read (F j) x - read (F j) y).natAbs ≤ levelCost d M L := by
  rw [(level_iff hf).mp (hp.level h) j,charge]
  have he (i) : (F j i * (c p i - c q i)).natAbs ≤ minorSize d M * (L+L) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hF j i) ((Int.natAbs_sub_le ..).trans (Nat.add_le_add (hc p i) (hc q i)))
  simpa [levelCost] using sum_abs_le _ univ he

theorem Floor.change (hf : Floor J c p x) (hc : ∀ p i, (c p i).natAbs ≤ L)
    (hu : ∀ i ∉ J, min (x i) (L+L) ≤ u i) : Floor J c p u := by
  intro q i hi
  have := hf q i hi
  have := hc q i
  have := hc p i
  have := hu i hi
  omega

theorem Recorded.move {a b : Row d} (hr : A.Recorded D x y a b)
    (hx : Residue D x u) (hy : Residue D y v) :
    A.Recorded D u v a b := by
  intro i
  convert dvd_add (hr i) (dvd_sub (hy i) (hx i)) using 1
  ring

end Spine
end VASS.Ordinary.Raw.Terminal
