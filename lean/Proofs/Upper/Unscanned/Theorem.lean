import Proofs.Upper.Unscanned.Gain

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

variable {d l r D S P R W T Q H K C p q : ℕ} {G w u v : List (Arc d)}
    {J U : Finset (Fin d)} {x y a b : Stocking d} {s t : List (Stage d)}
    {A : Spine d l r} {c : ℕ → Row d} {z : Fin (l+1) → Stocking d}
variable {m n : ℕ} {o j : Stocking d} {E : End d}

theorem unscanned : Unscanned := by
  intro d l r X Y _ G A V D P R W S T Q h v n z x y E F a b j k c
    hs ha hb hp hi hj he hl hr
  have hd := hb.le ha
  obtain ⟨u,o,hu,hu',hu'',hu'''⟩ := fixed_rule G V.active P R W S Q T D
    (A.node 0) x (z 0) E a j hs hd ha.updates hl (hj.margins _)
    (fun _ hw => he.floor.legal ha hp hw)
  obtain ⟨w,o',hw,hw',hw'',hw'''⟩ := fixed_rule (back G) V.active P R W S Q T D
    (A.node (Fin.last l)) y (z (Fin.last l)) F b k hs hd (reverse_update ha.updates) hr
    (hj.margins _) (fun _ hv => (he.floor.shift ha he.level).legal ha hp.reverse hv)
  have hcompat := he.compatible ha hp hu hw (by simpa [Stage.original] using hu''')
    (by simpa [Stage.original] using hw''')
  have hsafe := hp.safe ha (he.floor.shift ha (hp.inner hu))
  obtain ⟨m,hm,hm'⟩ := spine_rule.2 G A V D P R W S T Q h v n z o o'
    hs ha hb hi hj hcompat hsafe hu'' hw''
  have hv := hw.reverse
  rw [back_back] at hv
  refine ⟨(u++m)++back w,(hu.append hm).append hv,?_⟩
  rw [List.length_append,List.length_append,back_length]
  have hl₁ := Nat.mul_le_mul_left T (hs.s_pow (show 4 ≤ 7 by decide))
  have hl₂ := hs.charge (show 7 < 8 by decide) T
  have hl₃ := hs.charge (show 8 < 9 by decide) T
  omega

end VASS.Ordinary.Raw.Terminal
