import Proofs.Upper.Side.Potential

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

variable {d l r D S P R W T Q H K C p q : ℕ} {G w u v : List (Arc d)}
    {J U : Finset (Fin d)} {x y a b : Stocking d} {s t : List (Stage d)}
    {A : Spine d l r} {c : ℕ → Row d} {z : Fin (l+1) → Stocking d}

namespace Spine

theorem Potential.inner (hp : A.Potential G c)
    (hu : Run G ⟨p,x⟩ u ⟨q,y⟩) :
    InSpace A.matrix (fun i => (y i : ℤ) - x i - (c q i - c p i)) := by
  convert hp.space hu.walk using 1
  funext i
  have e : (y i : ℤ) = x i + effect u i := hu.effect_eq i
  rw [e,add_sub_cancel_left]

theorem Exterior.compatible (he : A.Exterior J c D p q x y s t)
    (ha : A.Valid G J S) (hp : A.Potential G c)
    (hu : Run G ⟨p,x⟩ u ⟨A.node 0,a⟩)
    (hv : Run (back G) ⟨q,y⟩ v ⟨A.node (Fin.last l),b⟩)
    (hl : ∀ i, (D : ℤ) ∣ effect u i - Stage.original s i)
    (hr : ∀ i, (D : ℤ) ∣ effect v i - Stage.original t i) :
    A.Compatible D a b := by
  constructor
  · convert ((he.level.sub (hp.inner hu)).add (hp.reverse.inner hv)).sub (hp.paths ha) using 1
    funext i
    unfold target
    ring
  · intro i
    have e₁ : (a i : ℤ) = x i + effect u i := hu.effect_eq i
    have e₂ : (b i : ℤ) = y i + effect v i := hv.effect_eq i
    convert dvd_add (dvd_sub (he.mod i) (hl i)) (hr i) using 1
    rw [target,e₁,e₂]
    ring

end Spine

theorem interval_run : IntervalRun := by
  intro d l r X Y _ G A V D P R W C S T Q p q h v n z x y s t c
    hs hc hh ha hb hp hi hj he hl hr
  have hd := hb.le ha
  obtain ⟨U,a,hs',hx,hz⟩ := hl.entry
  obtain ⟨U',a',ht',hy,hz'⟩ := hr.entry
  obtain ⟨u,b,hu,hu',hu'',hu'''⟩ := side_rule G V.active U h S P R Q T W C D
    p (A.node 0) x a (z 0) s hs hc hd hh hl.length hs' hx hz
    (fun _ hw => he.floor.legal ha hp hw)
  obtain ⟨w,b',hw,hw',hw'',hw'''⟩ := side_rule (back G) V.active U' h S P R Q T W C D
    q (A.node (Fin.last l)) y a' (z (Fin.last l)) t hs hc hd hh hr.length ht' hy hz'
    (fun _ hv => (he.floor.shift ha he.level).legal ha hp.reverse hv)
  have hcompat := he.compatible ha hp hu hw hu''' hw'''
  have hsafe := hp.safe ha (he.floor.shift ha (hp.inner hu))
  obtain ⟨m,hm,hm'⟩ := spine_rule.2 G A V D P R W S T Q h v n z b b'
    hs ha hb hi hj hcompat hsafe hu'' hw''
  have hv := hw.reverse
  rw [back_back] at hv
  refine ⟨(u++m)++back w,(hu.append hm).append hv,?_⟩
  rw [List.length_append,List.length_append,back_length]
  have hl₁ := hm'.trans (Nat.mul_le_mul_left _ (hs.s_pow (show 7 ≤ 143 by decide)))
  have hl₂ := hs.charge (show 143 < 144 by decide) T
  have hl₃ := hs.charge (show 144 < 145 by decide) T
  omega

end VASS.Ordinary.Raw.Terminal
