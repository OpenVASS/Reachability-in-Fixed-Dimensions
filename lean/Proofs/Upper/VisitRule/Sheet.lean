import Proofs.Upper.VisitRule.Clip
import Proofs.Upper.Abundance.Theorem

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {m : ℕ} {C : Fin m → List (Arc d)} {A D : End d}

def norm (b : ℕ) :=
  b + b*b + 2*b*b + markFactor b + (2*endFactor b+b+b+b)

theorem cost_le (h : norm b ≤ B) (ht : 0 < t) : lengthBound b t ≤ B*t*t := by
  unfold norm at h
  calc
    lengthBound b t ≤ t*t*(2*endFactor b+b) + t*t*b + t*t*b := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ ht)) le_rfl) (Nat.le_mul_of_pos_left _ (Nat.mul_pos ht ht))
    _ = (2*endFactor b+b+b+b)*t*t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t (by omega))

def sheet (x y : Config d) (S : Finset (Fin d)) (A D : End d) (C : Fin m → List (Arc d))
    (W : List (Arc d)) (b : ℕ) : Sheet d :=
  ⟨m,values C,effect W,clip b x,clip b y,S \ A.small,S \ D.small⟩

theorem sheet_size (hl : G.length ≤ b) (hv : BoundUpdates G b) (hc : Catalogue G C)
    (hm : m ≤ b) (hw : Walk G x.pc W y.pc) (hW : W.length ≤ b) (h : norm b ≤ B) :
    (sheet x y S A D C W b).Size B := by
  unfold norm at h
  have hb : b*b ≤ B := by omega
  refine ⟨hm.trans (by omega),?_,?_,fun _ => (min_le_right ..).trans (by omega),
    fun _ => (min_le_right ..).trans (by omega)⟩
  · intro j i
    obtain ⟨p,hp⟩ := (hc.simple i).1
    exact (effect_bound hp.subset j b (fun a ha => hv a ha j)).trans
      ((Nat.mul_le_mul_right b ((hc.simple i).length_le.trans hl)).trans hb)
  · intro j
    exact (effect_bound hw.subset j b (fun a ha => hv a ha j)).trans
      ((Nat.mul_le_mul_right b hW).trans hb)

theorem sheet_holds {n : Fin m → ℕ} (h : Balance C W x y n)
    (hx : Marks S x A T) (hy : Marks S y D T) (hn : ∀ i, T ≤ n i) (b : ℕ) :
    let P := sheet x y S A D C W b
    ∃ k, P.Equations x.stock y.stock k ∧ P.Requested x.stock y.stock k T := by
  intro P
  refine ⟨n,fun j => ⟨min_le_left ..,min_le_left ..,?_⟩,
    fun i hi => hx i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2,
    fun i hi => hy i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2,hn⟩
  dsimp only [P,sheet]
  rw [read_values];exact h j

theorem sheet_restore (hl : G.length ≤ b) (hv : BoundUpdates G b)
    (hr : ∀ i ∉ S, Silent G i) (hc : Catalogue G C) (hs : single C ≤ b)
    (ht : Tour G x.pc R) (hR : R.length ≤ b)
    (hw : Walk G x.pc W y.pc) (hW : W.length ≤ b)
    (ha : Prepared G S x.pc b A) (hd : Prepared (back G) S y.pc b D)
    (hx : Affordable G S x A) (hy : Affordable (back G) S y D)
    (h : norm b ≤ B) (a e : Stocking d) (n : Fin m → ℕ) (ht' : 0 < t)
    (he : (sheet x y S A D C W b).Equations a e n)
    (hm : (sheet x y S A D C W b).Requested a e n (t*B))
    (hn : ∀ i, n i ≤ t*t) :
    ∃ u, Run G (atStock x a) u (atStock y e) ∧ u.length ≤ B*t*t := by
  have hf := hx.relax ha hl hv hr (a := a) (fun i => (he i).1)
  have hg := hy.relax hd (by rw [back_length];exact hl) (Travel.reverse_update hv)
    (fun i hi => (hr i hi).reverse) (a := e) (fun i => (he i).2.1)
  have hq : t*markFactor b ≤ t*B := Nat.mul_le_mul_left t (by unfold norm at h;omega)
  have hg₁ : Marks S (atStock x a) A (t*markFactor b) :=
    fun i hi hu => hq.trans (hm.1 i (Finset.mem_sdiff.mpr ⟨hi,hu⟩))
  have hg₂ : Marks S (atStock y e) D (t*markFactor b) :=
    fun i hi hu => hq.trans (hm.2.1 i (Finset.mem_sdiff.mpr ⟨hi,hu⟩))
  have hb : Balance C W (atStock x a) (atStock y e) n := by
    intro i
    rw [← read_values]
    exact (he i).2.2
  obtain ⟨u,hu,hu'⟩ := realization G (atStock x a) (atStock y e) _ _ _ _ _ _ b t n ht' hv hc hs ht hR hw hW
    ha hd hf hg hg₁ hg₂ (fun i => hq.trans (hm.2.2 i)) hn hb
  exact ⟨_,hu,hu'.trans (cost_le h ht')⟩

end VASS.Ordinary.Raw
