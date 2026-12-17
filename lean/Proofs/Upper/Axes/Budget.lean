import Proofs.Upper.Axes.Join

/-! One elementary envelope for the modulus, access allowance, bridge
and total length. It is uniform in the dimension. -/

namespace VASS.Ordinary

open Bounds

def elementaryFamily {X : Type} (s : X → ℕ) : Family X :=
  ⟨fun c x => elementary c (s x),fun c _ => elementary_step c _⟩

theorem elementary_start {X : Type} (s : X → ℕ) : Within (elementaryFamily s) s :=
  ⟨0,fun _ => le_rfl⟩

namespace Axis

structure Parameters (a : ℕ) where
  d : ℕ
  A : Instance d
  D : ℕ
  h : D ≤ elementary a A.size

def accessCost (A : Instance d) (a b D : ℕ) :=
  elementary b (A.size+D+depth A D (elementary a A.size))

theorem budget (a b : ℕ) : ∃ c, ∀ {d : ℕ} (A : Instance d) (D : ℕ),
    D ≤ elementary a A.size →
    let K := accessCost A a b D
    K ≤ elementary c A.size ∧ total A D (elementary a A.size) K ≤ elementary c A.size := by
  let s := fun p : Parameters a => p.A.size
  let F := elementaryFamily s
  have hs : Within F s := elementary_start s
  have hd : Within F Parameters.d := hs.lower fun p => p.A.width_le
  have hD : Within F Parameters.D := ⟨a,fun p => p.h⟩
  have hL := hs.elementary a
  have hv := (Within.const 2).pow hs
  have hq : Within F (fun p => (Depth.controls p.A.graph).card) :=
    ((Within.const 2).mul hs).lower fun p =>
      (Depth.control_count _).trans (Nat.mul_le_mul_left _ p.A.count_le)
  have hn : Within F (fun p => width p.A p.D) := hq.mul (hD.pow hd)
  have hh : Within F (fun p => depth p.A p.D (elementary a p.A.size)) :=
    (hv.mul hL).add ((Within.const 2).mul (hv.mul hn))
  have hk : Within F (fun p => accessCost p.A a b p.D) := ((hs.add hD).add hh).elementary b
  have ht : Within F (fun p => total p.A p.D (elementary a p.A.size)
      (accessCost p.A a b p.D)) :=
    (hk.add (((hd.mul (((hk.add (.const 1)).mul hv).add (hv.mul hn))).mul hL).add hn)).add hk
  obtain ⟨c,hc⟩ := hk.pair ht
  refine ⟨c,?_⟩
  intro d A D h
  exact hc ⟨d,A,D,h⟩

end Axis

theorem flexible_split : FlexibleSplit := by
  obtain ⟨a,ha⟩ := common_modulus
  obtain ⟨b,hb⟩ := Access.split
  obtain ⟨c,hc⟩ := Axis.budget a b
  refine ⟨c,?_⟩
  intro d A h hn hr
  have hs : A.control A.source.pc := Or.inl rfl
  have ht : A.control A.target.pc := Or.inr (Or.inl rfl)
  obtain ⟨D,hD,h₀,h₁⟩ := ha A h hn _ hs
  obtain ⟨hk,hl⟩ := hc A D h₀
  rcases hb A D (Axis.depth A D (elementary a A.size)) hD (Instance.traffic h ht hs) hr
    with ⟨i,n,u,hu,he,hf⟩ | hd
  · exact Or.inl ⟨i,n,u,hu,he,fun p q y e hg => (hf p q y e hg).trans hk⟩
  exact Or.inr ((Axis.join hr hD h₁ hd).mono hl)

end VASS.Ordinary
