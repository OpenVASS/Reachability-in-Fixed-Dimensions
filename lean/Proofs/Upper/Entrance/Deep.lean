import Proofs.Upper.Entrance.Cut

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}
variable {P : Limits}


theorem High.use (h : High G p q S F y T K A) (hi : I ⊆ F)
    (hb : ∀ i ∈ S, b i ≤ B) (hx : ∀ i ∈ S, ((A+B : ℕ) : ℤ) ≤ x i)
    (hr : R ≤ T) (hs : F ⊆ S) :
    ∃ w, Walk G p w q ∧ Meets S I x b R w ∧ Meter y w R K A := by
  obtain ⟨w,hw,he,hm⟩ := h.travel R hr
  have hl : Legal S x w := Legal.increase he fun i hi =>
    (Int.ofNat_le.mpr (Nat.le_add_right _ _)).trans (hx i hi)
  refine ⟨w,hw,⟨hl,?_,?_⟩,hm⟩
  · intro i hi
    have ht : 0 ≤ (A : ℤ) + effect w i := Legal.finish he i hi
    have := hx i hi
    have := hb i hi
    omega
  · intro i ht
    have := le_mul_of_one_le_right (Int.natCast_nonneg R)
      (show 1 ≤ y i from h.direction.gain i (hi ht))
    have := hm.error i
    have := hx i (hs (hi ht))
    omega

theorem common (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (h : Comparison G p q S I x b (u ++ v) B) (hb : ∀ i ∈ S, b i ≤ N)
    (he : Below S x u Y) (hg : Y < B) (hm : routeHeight d N N Y (N+1) < B)
    (hs : ∀ i ∈ S, Reaches x u i (Limits.first d l z N)) :
    ∃ g, Capped G p q S I x b g (2^N) (routeSlope d l z)
      (Limits.first d l z N*(1+N) + Limits.depth d l z N) := by
  obtain ⟨r,hu,hv'⟩ := h.walk.cut
  have ht := h.after hv' (Finset.Subset.refl S) he hg
  obtain ⟨F,hf,hb',g,hh⟩ := high_travel G r q N N l z (2^N) Y v _ S hl hv hn
    hv' ht.legal he.exit
  have hi : I ⊆ F := by
    intro i hi
    by_contra h₀
    exact hb'.excludes (Finset.mem_sdiff.mpr ⟨h.inside hi,h₀⟩) hm
      (ht.hits _ (Finset.mem_inter.mpr ⟨hi,h.inside hi⟩))
  let Z := Limits.first d l z N
  let D := Limits.depth d l z N
  obtain ⟨a,ha,he',ha',hd⟩ := deep (A := D) hu hl hv (legal_cut h.legal).1 hs
  have hp : effort a ≤ Z*(1+N) := (effort_le ha.subset hv).trans (Nat.mul_le_mul_right _ he')
  have hx : ∀ i ∈ S, clip x (D+Z*(1+N)) i ≤ clip x (Z*(1+N)+D) i :=
    fun _ _ => clip_mono (Nat.add_comm ..).le _ _
  obtain ⟨hl',hb''⟩ := clipped_bridge ha' hp hx
  have hdeep (i) (he : i ∈ S) : (D : ℤ) ≤ (clip x (Z*(1+N)+D) + effect a) i := by
    have h₁ := hb'' i he
    rw [clip,Pi.add_apply,min_eq_right (hd i he)] at h₁
    exact h₁
  have hy := hh.direction
  refine ⟨g,⟨hy.origin,hy.norm,hy.sign,fun i h => hy.gain i (hi h)⟩,?_⟩
  intro R hr
  obtain ⟨w,hw,he,hg⟩ := hh.use hi hb hdeep hr hf
  have hs := (Meter.fixed hp R).join hg
  rw [zero_add,zero_add] at hs
  have hcost : routeCost d N N l z (2^N) ≤ D := Nat.le_add_right ..
  exact ⟨_,ha.append hw,he.before hl',hs.mono le_rfl (Nat.add_le_add_left hcost _)⟩

end VASS.Ordinary.Travel
